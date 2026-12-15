module

public import NavierStokes.Energy.PhysicalLimitEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# The strong initial trace from weak continuity and energy
-/

@[expose] public section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes

namespace Energy

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- An integrated upper bound on the kinetic energy gives strong right
continuity whenever the scalar pairing with the initial value is continuous. -/
theorem strong_initial_of_work {a b : ℝ} (hab : a ≤ b) {u : ℝ → X}
    (hu : ContinuousWithinAt (fun t => ⟪u t, u a⟫) (Icc a b) a)
    {p : ℝ → ℝ} (hp : Integrable p (timeMeasure a b))
    (he : ∀ t ∈ Icc a b, ‖u t‖ ^ 2 ≤ ‖u a‖ ^ 2 + 2 * (∫ r in Ioc a t, p r)) :
    ContinuousWithinAt u (Icc a b) a := by
  have hm : timeMeasure a b = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [hm] at hp
  have ht : Tendsto (fun t => ∫ r in Ioc a t, p r) (𝓝[Icc a b] a) (𝓝 0) := by
    have h := (intervalIntegral.continuousOn_primitive hp) a (left_mem_Icc.mpr hab)
    simpa only [ContinuousWithinAt, Ioc_self, setIntegral_empty] using h
  have hu' : Tendsto (fun t => ⟪u t, u a⟫) (𝓝[Icc a b] a) (𝓝 (‖u a‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact hu
  have hs : Tendsto (fun t => ‖u t - u a‖ ^ 2) (𝓝[Icc a b] a) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((ht.add (tendsto_const_nhds (x := ‖u a‖ ^ 2))).sub hu')
    rw [zero_add, sub_self, mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ h
    filter_upwards [self_mem_nhdsWithin] with t hmem
    rw [norm_sub_sq_real]
    linarith only [he t hmem]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem dual_power_integrable [CompleteSpace X] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → X} {g : α → StrongDual ℝ X}
    (hg : MemLp g 2 μ) (hu : MemLp u 2 μ) : Integrable (fun t => g t (u t)) μ := by
  let A : StrongDual ℝ X →L[ℝ] X :=
    (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h := hg.continuousLinearMap_comp A
  refine (L2.integrable_inner (𝕜 := ℝ) (h.toLp _) (hu.toLp _)).congr ?_
  filter_upwards [h.coeFn_toLp, hu.coeFn_toLp] with t ht hw
  rw [ht, hw]
  exact congrArg (fun L : StrongDual ℝ X => L (u t)) ((toDual ℝ X).apply_symm_apply (g t))

end Energy

namespace Domain

variable {d : ℕ} {D : Domain d} {a b ν : ℝ} {u : D.Path} {f : Force d}

theorem EnergyFrom.strong_initial {g : ℝ → D.Derivs (Point d)}
    (he : D.EnergyFrom u g f a b) (hab : a ≤ b) (hu : D.WeakOn u a b)
    (hp : Integrable (D.power u f) (timeMeasure a b)) :
    ContinuousWithinAt u (Icc a b) a := by
  apply Energy.strong_initial_of_work hab (hu (u a) a (left_mem_Icc.mpr hab)) hp
  intro t ht
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => sq_nonneg _))).trans (he t ht)

theorem GraphEnergyFrom.strong_initial {w : ℝ → D.VGraph} {g : ℝ → D.VDual}
    (he : D.GraphEnergyFrom u w g ν a b) (hν : 0 ≤ ν) (hab : a ≤ b) (hu : D.WeakOn u a b)
    (hg : MemLp g 2 (timeMeasure a b)) (hw : MemLp w 2 (timeMeasure a b)) :
    ContinuousWithinAt u (Icc a b) a := by
  apply Energy.strong_initial_of_work hab (hu (u a) a (left_mem_Icc.mpr hab))
    (Energy.dual_power_integrable hg hw)
  intro t ht
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hν)
    (integral_nonneg fun _ => sq_nonneg _))).trans (he t ht)

end Domain
end NavierStokes
