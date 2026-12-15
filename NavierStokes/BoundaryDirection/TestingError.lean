module

public import NavierStokes.BoundaryDirection.TestingAdjoint
public import NavierStokes.BoundaryEntry.Time
public import NavierStokes.Linear.SmoothingTransfer
public import NavierStokes.Energy.WeakPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Estimating the velocity correction at the adjoint terminal time -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Smoothing Real

variable {d : ℕ} {D : Domain d} {G : Background d} {a b p q s t h δ B M σ : ℝ}
  {R : ℝ → ℝ → Point d → Point d} {k : ℕ}


open Linear.Boundary Stokes Strong

variable {A L : ℝ} {g : ℝ → ℝ} {f z e l : D.Path}
  {w v : ℝ → D.VGraph} {y : D.VGraph}

private theorem test_error (hs : a ≤ s) (hl : s-a ≤ 1)
    (hv : Linear.Solution D.massInclusion (G.reversed D a s) a s y 0 v l)
    (hy : ‖D.massInclusion y‖ = 1)
    (hM : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.reversed D a s) a s M)
    (hg : TimeBound a s g A)
    (he : ∀ᵐ t ∂timeMeasure a s, ∀ x : D.VGraph, |⟪f t,D.massInclusion x⟫| ≤ g t * ‖x‖) :
    |∫ t, ⟪f t,D.massInclusion (v (reflect a s t))⟫ ∂timeMeasure a s| ≤
      A * Real.sqrt (Real.exp (M^2)) := by
  have hc : ContinuousOn (fun t => ‖v (reflect a s t)‖) (Icc a s) :=
    hv.strong.continuous.norm.comp (reflect_continuous a s).continuousOn (fun _ hz => reflect_mem hz)
  have hm : MemLp (fun t => ‖v (reflect a s t)‖) 2 (timeMeasure a s) :=
    (Energy.Galerkin.continuous_memLp_two hc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hn : ‖hm.toLp _‖ ≤ Real.sqrt (Real.exp (M^2)) := by
    rw [Real.le_sqrt (norm_nonneg _) (by positivity),norm_sq_interval hm hs]
    simp only [Real.norm_eq_abs,abs_norm]
    change (∫ t in a..s, (fun r => ‖v r‖^2) (a+s-t)) ≤ _
    rw [intervalIntegral.integral_comp_sub_left (f := fun r => ‖v r‖^2) (a+s),
      add_sub_cancel_left,add_sub_cancel_right]
    exact hv.mass_integral hs hl hy hM
  obtain ⟨hg,ha⟩ := hg
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (int_pair hm hg) ?_).trans ?_
  · filter_upwards [he] with t ht
    rw [Real.norm_eq_abs,Real.inner_apply,mul_comm]
    exact ht _
  rw [← Energy.inner_toLp_eq_integral hm hg,mul_comm A]
  exact (real_inner_le_norm _ _).trans (mul_le_mul hn ha (norm_nonneg _) (by positivity))

private theorem test_full (hs : a ≤ s) (hl : s-a ≤ 1)
    (hv : Linear.Solution D.massInclusion (G.reversed D a s) a s y 0 v l)
    (hy : ‖D.massInclusion y‖ = 1)
    (hM : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.reversed D a s) a s M)
    (hg : TimeBound a s g A) (hz : Continuous z)
    (he : ∀ᵐ t ∂timeMeasure a s, ∀ x : D.VGraph, |⟪f t+z t,D.massInclusion x⟫| ≤ g t * ‖x‖)
    (hZ : |∫ t, ⟪z t,D.massInclusion (v (reflect a s t))⟫ ∂timeMeasure a s| ≤ L) :
    (∫ t, ⟪f t,D.massInclusion (v (reflect a s t))⟫ ∂timeMeasure a s) ≤
      L + A * Real.sqrt (Real.exp (M^2)) := by
  have hi : Integrable (fun t => ⟪z t,D.massInclusion (v (reflect a s t))⟫) (timeMeasure a s) :=
    (hz.continuousOn.inner (𝕜 := ℝ) (D.massInclusion.continuous.comp_continuousOn
      (hv.strong.continuous.comp (reflect_continuous a s).continuousOn
        (fun _ ht => reflect_mem ht)))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  by_cases hf : Integrable (fun t => ⟪f t,D.massInclusion (v (reflect a s t))⟫) (timeMeasure a s)
  · have h := (le_abs_self _).trans (test_error (f := f+z) hs hl hv hy hM hg he)
    simp only [Pi.add_apply,inner_add_left] at h
    rw [integral_add hf hi] at h
    linarith only [h,(abs_le.mp hZ).1]
  rw [integral_undef hf]
  exact add_nonneg ((abs_nonneg _).trans hZ) (mul_nonneg hg.nonneg (Real.sqrt_nonneg _))

set_option maxHeartbeats 500000 in
theorem test_correction [NeZero d] (D : Domain d) (G : Background d) (p q : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h σ δ B A : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    0 < σ → 0 < δ → 0 ≤ B →
    ∀ {R} (r : LinearOscillation D a h σ k B R)
      {w : ℝ → D.VGraph} {f e : D.Path} {g : ℝ → ℝ},
    Linear.Solution D.massInclusion (G.forward D) a (a+h) 0 f w e →
    TimeBound a (a+h) g A →
    (∀ᵐ t ∂timeMeasure a (a+h), ∀ x : D.VGraph,
      |⟪f t + r.path t (t/δ^2),D.massInclusion x⟫| ≤ g t * ‖x‖) →
    ‖D.massInclusion (w (a+15*h/16))‖ ≤ C*h⁻¹^N*(B*δ^(2*k)+A) := by
  obtain ⟨C,hC,N,hN⟩ := test_oscillation D G p q k
  obtain ⟨M,hM,hj⟩ := JetBound.compact (G.backward_smooth D) (isCompact_Icc (a := p) (b := q)) 0
  let K := max C (Real.sqrt (Real.exp (M^2)))
  have hk : 1 ≤ K := hC.trans (le_max_left _ _)
  refine ⟨K,hk,N,?_⟩
  intro a h σ δ B A ha hb hh hσ hd hB R r w f e g hw hg he
  have ht := hh.1
  have hA := hg.nonneg
  have hK := zero_lt_one.trans_le hk
  let s := a+15*h/16
  have hs : a ≤ s := by unfold s; linarith
  have hb' : s ≤ a+h := by unfold s; linarith
  have hl : s-a ≤ 1 := by linarith [hh.2]
  change ‖D.massInclusion (w s)‖ ≤ _
  by_cases hz : D.massInclusion (w s) = 0
  · rw [hz,norm_zero]; positivity
  let y := ‖D.massInclusion (w s)‖⁻¹ • w s
  have hn := norm_pos_iff.mpr hz
  have hy : ‖D.massInclusion y‖ = 1 := by
    unfold y
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  obtain ⟨v,l,hv⟩ := Linear.solve (i := D.massInclusion) D.massInclusion_compact
    D.massInclusion_injective (G.reversed_smooth D a s).continuous.continuousOn
    (show MemLp (0 : ℝ → D.Velocity) 2 (timeMeasure a s) from MemLp.zero) hs y
  have hu := hw.restrict le_rfl hs hb'
  rw [hw.strong.initial] at hu
  have hp := (G.dual D a s).pairing hs hu hv
  rw [map_zero,inner_zero_left,zero_add] at hp
  have hm : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.reversed D a s) a s M :=
    ⟨(G.reversed_smooth D a s).continuous.continuousOn,
      fun t hz => (hj _ (Icc_subset_Icc ha (hb'.trans hb) (reflect_mem hz))).base⟩
  have hi := test_full (f := f) (z := fun t => r.path t (t/δ^2)) hs hl hv hy hm
    (hg.restrict le_rfl hb') (r.path_smooth.continuous.comp
      (continuous_id.prodMk (continuous_id.div_const _)))
    (ae_mono (timeMeasure_mono le_rfl hb') he) (hN ha hb hh hσ hd hB r hy hv)
  unfold y at hp
  rw [map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
    ← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul] at hp
  refine (hp.trans_le hi).trans ?_
  rw [mul_add,mul_comm A]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_mul_of_one_le_right
      hK.le (one_le_pow₀ (one_le_inv₀ ht |>.mpr hh.2)))) hA)

end NavierStokes.BoundaryDirection
