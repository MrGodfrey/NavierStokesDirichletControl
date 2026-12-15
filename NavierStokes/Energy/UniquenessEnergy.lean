module

public import NavierStokes.Energy.UniquenessDerivative
public import NavierStokes.Energy.DriftEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Absorbing the nonlinear term in the relative energy inequality -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {a b : ℝ} {x : D.Velocity}
  {u : D.Path} {v w : ℝ → D.VGraph} {f : ℝ → D.Velocity}

set_option maxHeartbeats 500000 in
theorem relative_absorb (hd : d = 2 ∨ d = 3) (hw : ContinuousOn w (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ (y : D.VGraph) (q : D.Velocity),
      (∀ z : D.VGraph, ⟪D.VEmbed z,q⟫ + ⟪z.val.snd,(w t).val.snd⟫ +
        D.trilinear hd (w t) (w t) z = 0) →
      2 * (D.testedRate hd (w t) y - ⟪D.VEmbed y - D.VEmbed (w t),q⟫) -
        2 * ‖y.val.snd‖^2 ≤ C * ‖D.VEmbed y - D.VEmbed (w t)‖^2 := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  obtain ⟨K,hK,hk⟩ := D.VEmbedFour_sq_absorb hd
    (show 0 ≤ (d : ℝ) * |M| by positivity) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨2 * (1+K),by positivity,fun t ht y q hq => ?_⟩
  have hb (z : D.VGraph) : D.trilinear hd z z (w t) ≤ ‖z‖^2 + K * ‖D.VEmbed z‖^2 := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine ((D.trilinear hd z z).le_opNorm _).trans ?_
    refine (mul_le_mul (D.trilinear_dual_le hd z z) ((hM t ht).trans (le_abs_self _))
      (norm_nonneg _) (by positivity)).trans ?_
    have H := hk z
    rw [one_mul] at H
    convert H using 1
    ring
  have he (z : D.VGraph) : D.restingLoad hd (w t) z = ⟪D.VEmbed z,q⟫ := by
    rw [D.restingLoad_apply, real_inner_comm z.val.snd (w t).val.snd]
    linarith only [hq z]
  have ha := D.rate_expansion hd (w t) y
  rw [he] at ha
  rw [← map_sub D.VEmbed]
  linarith only [ha,hb (y - w t)]

private theorem correction_bound {C : ℝ} {R L E : ℝ → ℝ}
    (hR : AbsolutelyContinuousOnInterval R a b)
    (hL : IntegrableOn L (Ioo a b)) (hE : IntegrableOn E (Ioo a b))
    (h : ∀ᵐ t ∂timeMeasure a b, deriv R t - 2 * L t ≤ C * E t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    R t - R a - 2 * (∫ s in Ioc a t, L s) ≤ C * ∫ s in Ioc a t, E s := by
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl ht.2
  have hrt := hR.mono (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hrt.intervalIntegrable_deriv
  have he := hrt.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo] at he
  rw [← he,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul,← integral_const_mul,← integral_sub hi ((hL.mono_set hsub).const_mul _)]
  exact integral_mono_ae (hi.sub ((hL.mono_set hsub).const_mul _))
    ((hE.mono_set hsub).const_mul _) (ae_mono (timeMeasure_mono le_rfl ht.2) h)

private theorem sq_integrable {X : Type*} [NormedAddCommGroup X] {F : ℝ → X}
    (h : MemLp F 2 (timeMeasure a b)) :
    IntegrableOn (fun t => ‖F t‖^2) (Ioo a b) := by
  have h' : MemLp F (↑(2 : ℕ)) (timeMeasure a b) := by simpa
  exact h'.integrable_norm_pow (by decide)

theorem LerayHopf.relative_energy (hd : d = 2 ∨ d = 3) (h : D.LerayHopf x 0 u a b)
    (hab : a < b) (hw : ContinuousOn w (Icc a b)) (h0 : D.VEmbed (w a) = x)
    (hf : MemLp f 2 (timeMeasure a b))
    (hp : ∀ t ∈ Icc a b, D.VEmbed (w t) = D.VEmbed (w a) + ∫ s in Ioc a t, f s)
    (hs : ∀ᵐ t ∂timeMeasure a b, ∀ z : D.VGraph, ⟪D.VEmbed z,f t⟫ +
      ⟪z.val.snd,(w t).val.snd⟫ + D.trilinear hd (w t) (w t) z = 0) :
    IntegrableOn (fun t => ‖u t - D.VEmbed (w t)‖^2) (Ioo a b) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b,
      ‖u t - D.VEmbed (w t)‖^2 ≤ C * ∫ s in Ioc a t, ‖u s - D.VEmbed (w s)‖^2 := by
  obtain ⟨g,hg,henergy,_⟩ := h.energy
  obtain ⟨v,hv,he⟩ := hg.exists_graph h.dirichlet
  obtain ⟨hr,hder⟩ := h.relative_deriv hd hab hv (he.mono fun _ ht => ht.1) hw hf hp
  obtain ⟨C,hC,hbound⟩ := relative_absorb hd hw
  have hm : MemLp w 2 (timeMeasure a b) :=
    (Energy.Galerkin.continuous_memLp_two hw).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hi : IntegrableOn (fun t => ‖u t - D.VEmbed (w t)‖^2) (Ioo a b) :=
    sq_integrable (hg.1.sub (hm.continuousLinearMap_comp D.VEmbed))
  refine ⟨hi,C,hC,fun t ht => ?_⟩
  have hk : ∀ᵐ s ∂timeMeasure a b, deriv (relativeCorrection u w) s - 2 * ‖g s‖^2 ≤
      C * ‖u s - D.VEmbed (w s)‖^2 := by
    filter_upwards [he,hder,hs,ae_restrict_mem measurableSet_Ioo] with s hv' hd' hs' hm'
    rw [hd',← hv'.1,← hv'.2]
    exact hbound s (Ioo_subset_Icc_self hm') (v s) (f s) hs'
  have hb := correction_bound hr (sq_integrable hg.2.1) hi hk ht
  have hy := henergy t ht
  simp only [power,Pi.zero_apply,inner_zero_left,integral_zero,mul_zero,add_zero] at hy
  simp only [relativeCorrection,h0,← h.initial,real_inner_self_eq_norm_sq] at hb
  rw [norm_sub_sq_real]
  linarith only [hy,hb]

end NavierStokes.Domain
