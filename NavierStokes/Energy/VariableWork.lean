module

public import NavierStokes.Energy.PhysicalInitial
public import NavierStokes.Energy.NonlinearInterpolation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Convergence of the work of a varying external load

The load converges strongly, and the velocity weakly, in their respective
square-integrable path spaces.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Energy

variable {X α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem work_norm_le {f : α → StrongDual ℝ X} {u : α → X}
    (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) :
    ‖∫ t, f t (u t) ∂μ‖ ≤ lpNorm f 2 μ * lpNorm u 2 μ := by
  have hm := dual_power_integrable hf hu
  have h := (lpNorm_of_pointwise_product hf hu hm.aestronglyMeasurable
    (a := 1) (b := 1) zero_lt_one zero_lt_one zero_le_one (p := 2) (q := 2) (r := 1)
    zero_lt_one (by norm_num) (by norm_num) (by
      filter_upwards with t
      simpa only [Real.rpow_one, one_mul] using (f t).le_opNorm (u t))).2
  rw [lpNorm_one_eq_integral_norm hm.aestronglyMeasurable, Real.rpow_one,
    Real.rpow_one, one_mul] at h
  exact (norm_integral_le_integral_norm _).trans h

variable {l : Filter ι} {C a b s t : ℝ}

theorem WeakL2.dual_varying {y : ι → α → X} {v : α → X}
    (h : WeakL2 μ l y v) (hC : ∀ i, lpNorm (y i) 2 μ ≤ C)
    {F : ι → α → StrongDual ℝ X} {f : α → StrongDual ℝ X}
    (hF : ∀ i, MemLp (F i) 2 μ) (hf : MemLp f 2 μ)
    (ht : Tendsto (fun i => lpNorm (fun t => F i t - f t) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ t, F i t (y i t) ∂μ) l (𝓝 (∫ t, f t (v t) ∂μ)) := by
  have he : Tendsto (fun i => ∫ t, (F i t - f t) (y i t) ∂μ) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i =>
      (work_norm_le ((hF i).sub hf) (h.mem i)).trans
        (mul_le_mul_of_nonneg_left (hC i) ENNReal.toReal_nonneg)) ?_
    simpa only [zero_mul] using! ht.mul (tendsto_const_nhds (x := C))
  have hw := he.add (h.dual hf)
  rw [zero_add] at hw
  refine hw.congr' (Eventually.of_forall fun i => ?_)
  simp only [sub_apply]
  rw [integral_sub (dual_power_integrable (hF i) (h.mem i))
    (dual_power_integrable hf (h.mem i)), sub_add_cancel]

theorem WeakL2.dual_varying_interval {y : ι → ℝ → X} {v : ℝ → X}
    (h : WeakL2 (timeMeasure a b) l y v) (ha : a ≤ s) (hb : t ≤ b)
    (hC : ∀ i, lpNorm (y i) 2 (timeMeasure a b) ≤ C)
    {F : ι → ℝ → StrongDual ℝ X} {f : ℝ → StrongDual ℝ X}
    (hF : ∀ i, MemLp (F i) 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (ht : Tendsto (fun i => lpNorm (fun r => F i r - f r) 2 (timeMeasure a b)) l (𝓝 0)) :
    Tendsto (fun i => ∫ r in Ioc s t, F i r (y i r)) l (𝓝 (∫ r in Ioc s t, f r (v r))) := by
  have hm := timeMeasure_Ioc_le ha hb
  refine (h.interval ha hb).dual_varying (C := C) (fun i => ?_)
    (fun i => (hF i).mono_measure hm) (hf.mono_measure hm) ?_
  · exact (ENNReal.toReal_mono (h.mem i).eLpNorm_ne_top (eLpNorm_mono_measure _ hm)).trans (hC i)
  · exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun i => ENNReal.toReal_mono ((hF i).sub hf).eLpNorm_ne_top (eLpNorm_mono_measure _ hm)) ht

end NavierStokes.Energy
