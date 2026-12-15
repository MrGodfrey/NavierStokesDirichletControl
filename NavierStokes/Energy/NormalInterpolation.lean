module

public import NavierStokes.Energy.NonlinearInterpolation
public import NavierStokes.Energy.TimeWork
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consequences of a fourth-power interpolation bound

These estimates use the full graph norm. They do not require a Poincaré
inequality or any zero-trace hypothesis.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace NavierStokes.Energy

theorem fourth_power_bound {x m S r : ℝ} (hm : 0 ≤ m) (hS : 0 ≤ S) (hr : 0 ≤ r)
    (h : x ^ 4 ≤ m * (S * r) ^ 3) :
    x ≤ S ^ (3 / 4 : ℝ) * m ^ (1 / 4 : ℝ) * r ^ (3 / 4 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  refine h.trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hS, ← Real.rpow_mul_natCast hm,
    ← Real.rpow_mul_natCast hr]
  norm_num
  ring

private theorem quarter_exponents :
    ∃ p q : ℝ≥0∞, p.HolderTriple q 2 ∧ p * ENNReal.ofReal (1/4) = 2 ∧
      q * ENNReal.ofReal (3/4) = 2 := by
  let p : ℝ≥0 := 8
  let q : ℝ≥0 := 8 / 3
  have hp : p ≠ 0 := by norm_num [p]
  have hq : q ≠ 0 := by norm_num [q]
  refine ⟨p, q, ⟨?_⟩, ?_, ?_⟩
  · rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_inv hp, ← ENNReal.coe_inv hq,
      ← ENNReal.coe_add, ← ENNReal.coe_inv (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
    norm_num [p, q]
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [p]
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [q]

variable {V H W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {i : V →L[ℝ] H} {j : V →L[ℝ] W} {S : ℝ}
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem quarter_path_estimate (hS : 0 ≤ S)
    (h : ∀ x, ‖j x‖ ^ 4 ≤ ‖i x‖ * (S * ‖x‖) ^ 3)
    {u : α → V} (hu : MemLp u 2 μ) :
    lpNorm (fun t => j (u t)) 2 μ ≤
      S ^ (3/4 : ℝ) * lpNorm (fun t => i (u t)) 2 μ ^ (1/4 : ℝ) *
      lpNorm u 2 μ ^ (3/4 : ℝ) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := quarter_exponents
  refine (lpNorm_of_pointwise_product (hu.continuousLinearMap_comp i) hu
    (hu.continuousLinearMap_comp j).aestronglyMeasurable
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 3/4)
    (Real.rpow_nonneg hS (3/4)) (p := p) (q := q) (r := 2) (by norm_num) hp hq ?_).2
  exact Eventually.of_forall fun t =>
    fourth_power_bound (norm_nonneg _) hS (norm_nonneg _) (h (u t))

theorem quarter_path_tendsto (hS : 0 ≤ S)
    (h : ∀ x, ‖j x‖ ^ 4 ≤ ‖i x‖ * (S * ‖x‖) ^ 3)
    {ι : Type*} {l : Filter ι} {u : ι → α → V} {v : α → V}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    {C : ℝ} (hC : ∀ n, lpNorm (u n) 2 μ ≤ C)
    (ht : Tendsto (fun n => lpNorm (fun t => i (u n t) - i (v t)) 2 μ) l (𝓝 0)) :
    Tendsto (fun n => lpNorm (fun t => j (u n t) - j (v t)) 2 μ) l (𝓝 0) := by
  have hb (n : ι) : lpNorm (fun t => j (u n t) - j (v t)) 2 μ ≤
      S ^ (3/4 : ℝ) * lpNorm (fun t => i (u n t) - i (v t)) 2 μ ^ (1/4 : ℝ) *
      (C + lpNorm v 2 μ) ^ (3/4 : ℝ) := by
    have he := quarter_path_estimate hS h ((hu n).sub hv)
    simp only [Pi.sub_apply, map_sub] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.rpow_nonneg hS _)
      (Real.rpow_nonneg lpNorm_nonneg _)))
    exact Real.rpow_le_rpow lpNorm_nonneg
      ((lpNorm_sub_le (hu n) (by norm_num)).trans (add_le_add_left (hC n) _)) (by norm_num)
  refine squeeze_zero (fun _ => lpNorm_nonneg) hb ?_
  have hp : (0:ℝ) < 1/4 := by norm_num
  simpa only [Real.zero_rpow hp.ne', mul_zero, zero_mul] using
    (((tendsto_const_nhds (x := S ^ (3/4 : ℝ))).mul (ht.rpow_const (Or.inr hp.le))).mul
      (tendsto_const_nhds (x := (C + lpNorm v 2 μ) ^ (3/4 : ℝ))))

end NavierStokes.Energy
