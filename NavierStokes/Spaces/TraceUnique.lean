module

public import NavierStokes.Spaces.TraceBound
public import NavierStokes.Spaces.LinearTrace
import Mathlib.Tactic.Positivity

/-!
# The restriction graph is single-valued

The operator norm in the smooth estimate is bounded by the ℓ² norm
of all coordinate derivatives. The resulting estimate is closed in the
product of the jet and wall norms, and applies to differences as well.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E]

theorem l2_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (u : Lp E 2 μ) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  have h : 0 ≤ ∫ x, ‖u x‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt h]

variable [NormedSpace ℝ E]

theorem derivative_sq_le (A : Point d →L[ℝ] E) :
    ‖A‖^2 ≤ ∑ i, ‖A (axis i)‖^2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  apply A.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  have he : A x = ∑ i, x i • A (axis i) := by
    have H := congrArg A ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x)
    simpa only [map_sum, map_smul, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, axis] using H.symm
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖x i‖) (fun i => ‖A (axis i)‖)

theorem Represents.energy_le {z : D.Jet E} {f : Point d → E} (hf : D.Represents z f) :
    (∫ x, traceEnergy f x ∂D.bulk) ≤ ‖z‖^2 := by
  have hu : Integrable (fun x => ‖z.fst x‖^2) D.bulk :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z.fst)).mp (Lp.memLp _)
  have hg (i : Fin d) : Integrable (fun x => ‖z.snd i x‖^2) D.bulk :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (z.snd i))).mp (Lp.memLp _)
  have hs := integrable_finsetSum Finset.univ (fun i _ => hg i)
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp_rw [l2_norm_sq]
  rw [← integral_finsetSum _ (fun i _ => hg i), ← integral_add hu hs]
  apply integral_mono_ae (D.traceEnergy_integrable hf.1) (hu.add hs)
  filter_upwards [hf.2.1, ae_all_iff.mpr hf.2.2] with x hx hx'
  change traceEnergy f x ≤ ‖z.fst x‖^2 + ∑ i, ‖z.snd i x‖^2
  simp only [traceEnergy, hx, hx']
  exact add_le_add_right (derivative_sq_le (fderiv ℝ f x)) _

theorem Represents.sub {z w : D.Jet E} {f g : Point d → E}
    (hf : D.Represents z f) (hg : D.Represents w g) :
    D.Represents (z-w) (f-g) := by
  refine ⟨hf.1.sub hg.1, (Lp.coeFn_sub z.fst w.fst).trans (hf.2.1.sub hg.2.1), ?_⟩
  intro i
  refine (Lp.coeFn_sub (z.snd i) (w.snd i)).trans ?_
  filter_upwards [hf.2.2 i, hg.2.2 i] with x hx hy
  rw [Pi.sub_apply, hx, hy, fderiv_sub (hf.1.differentiable (by simp) x)
    (hg.1.differentiable (by simp) x)]
  rfl

theorem traceJets_sub {a b : D.Jet E × D.Wall E}
    (ha : a ∈ D.traceJets E) (hb : b ∈ D.traceJets E) :
    a - b ∈ D.traceJets E := by
  obtain ⟨f,hf,he⟩ := ha
  obtain ⟨g,hg,he'⟩ := hb
  exact ⟨f-g, hf.sub hg, (Lp.coeFn_sub _ _).trans (he.sub he')⟩

theorem traceClosure_sub {a b : D.Jet E × D.Wall E}
    (ha : a ∈ closure (D.traceJets E)) (hb : b ∈ closure (D.traceJets E)) :
    a - b ∈ closure (D.traceJets E) := by
  let F := fun x : (D.Jet E × D.Wall E) × (D.Jet E × D.Wall E) => x.1 - x.2
  have h : (a,b) ∈ closure ((D.traceJets E) ×ˢ (D.traceJets E)) := by
    rw [closure_prod_eq]
    exact ⟨ha,hb⟩
  have hc : Continuous F := continuous_fst.sub continuous_snd
  change F (a,b) ∈ closure (D.traceJets E)
  refine closure_mono ?_ (mem_closure_image hc.continuousAt h)
  rintro _ ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
  exact traceJets_sub hx hy

variable [NeZero d] [CompleteSpace E]

/-- The smooth restriction estimate extends to the closed graph. -/
theorem trace_bound (D : Domain d) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ closure (D.traceJets E), ‖p.2‖ ≤ C * ‖p.1‖ := by
  obtain ⟨C,hC,H⟩ := D.trace_energy_estimate E
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  let S := {p : D.Jet E × D.Wall E | ‖p.2‖ ≤ Real.sqrt C * ‖p.1‖}
  have hc : IsClosed S := isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)
  suffices h : D.traceJets E ⊆ S from fun _ hp => closure_minimal h hc hp
  rintro p ⟨f,hf,he⟩
  change ‖p.2‖ ≤ Real.sqrt C * ‖p.1‖
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt hC, l2_norm_sq]
  have hEq : (∫ x, ‖p.2 x‖^2 ∂D.surface) = ∫ x, ‖f x‖^2 ∂D.surface := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [hEq]
  exact (H f hf.1).trans (mul_le_mul_of_nonneg_left hf.energy_le hC)

omit [NeZero d] in
theorem HasTrace.mem_traceClosure {u : D.Bulk E} {g : D.Derivs E} {h : D.Wall E}
    (hh : D.HasTrace u h) (hg : D.HasGrad u g) :
    (WithLp.toLp 2 (u,g), h) ∈ closure (D.traceJets E) := by
  obtain ⟨g',hg',hc⟩ := hh
  obtain rfl := hg.unique hg'
  exact hc

theorem HasTrace.unique {u : D.Bulk E} {h k : D.Wall E}
    (hh : D.HasTrace u h) (hk : D.HasTrace u k) : h = k := by
  obtain ⟨g,hg,hc⟩ := hh
  obtain ⟨C,_,H⟩ := D.trace_bound E
  have he := H _ (traceClosure_sub hc (hk.mem_traceClosure hg))
  change ‖h-k‖ ≤ C * ‖(WithLp.toLp 2 (u,g) : D.Jet E) - WithLp.toLp 2 (u,g)‖ at he
  simp only [sub_self, norm_zero, mul_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem HasTrace.eq_zero_of_h10 {u : D.Bulk E} {h : D.Wall E}
    (hh : D.HasTrace u h) (hu : D.H10 u) : h = 0 :=
  hh.unique hu.zero_trace

/-- The same bound for arbitrary traces when the weak gradient is specified. -/
theorem hasTrace_bound (D : Domain d) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : D.Bulk E} {g : D.Derivs E} {h : D.Wall E},
      D.HasTrace u h → D.HasGrad u g → ‖h‖ ≤ C * ‖(WithLp.toLp 2 (u,g) : D.Jet E)‖ := by
  obtain ⟨C,hC,H⟩ := D.trace_bound E
  exact ⟨C,hC,fun hh hg => H _ (hh.mem_traceClosure hg)⟩

end NavierStokes.Domain
