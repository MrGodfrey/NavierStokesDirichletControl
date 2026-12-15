module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Blocks for a smooth extension across a hyperplane

At order n the polynomial vanishing at 1,2,…,2^(n−1) supplies a finite
linear combination of negative dilations with the first n moments zero.
A common rescaling sets the n-th moment and makes all lower absolute
moments arbitrarily small.
-/

@[expose] public section

open Filter Polynomial
open scoped Topology

noncomputable section

namespace NavierStokes.Whitney

def poly (n : ℕ) : ℝ[X] := ∏ i ∈ Finset.range n, (X - C (2^i))

abbrev Index (n : ℕ) := ↥(poly n).support

theorem poly_zero {k n : ℕ} (h : k < n) : (poly n).eval (2^k) = 0 := by
  rw [poly,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

theorem poly_ne (n : ℕ) : (poly n).eval (2^n) ≠ 0 := by
  rw [poly,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2))
    (Finset.mem_range.mp hi)).ne'

def speed (n : ℕ) (R : ℝ) (i : Index n) : ℝ := R * 2^i.val

def coeff (n : ℕ) (c R : ℝ) (i : Index n) : ℝ :=
  c * (poly n).coeff i.val / R^n

theorem block_sum (n : ℕ) (c R : ℝ) (k : ℕ) :
    (∑ i, coeff n c R i * (-speed n R i)^k) =
      c / R^n * (-R)^k * (poly n).eval (2^k) := by
  rw [eval_eq_sum,sum_def,← Finset.sum_coe_sort (poly n).support,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff,speed,← neg_mul,mul_pow,← pow_mul,← pow_mul,mul_comm i.val k]
  ring

theorem block_small {n k : ℕ} (h : k < n) (c : ℝ) :
    Tendsto (fun R => ∑ i, ‖coeff n c R i * (-speed n R i)^k‖) atTop (𝓝 0) := by
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Index n))) (M := ℝ)]
  apply tendsto_finsetSum
  intro i _
  have ht := (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (α := ℝ) (n := n-k) (by omega))).const_mul
    (c * (poly n).coeff i.val * (-(2:ℝ)^i.val)^k)
  rw [mul_zero] at ht
  refine (tendsto_zero_iff_norm_tendsto_zero.mp ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  apply congrArg norm
  simp only [Function.comp_apply,coeff,speed,← mul_neg,mul_pow]
  have hp : R^n = R^k * R^(n-k) := by rw [← pow_add,Nat.add_sub_of_le h.le]
  rw [hp]
  field_simp

theorem exists_scale (n : ℕ) (c : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ k < n, (∑ i, ‖coeff n c R i * (-speed n R i)^k‖) ≤ (1/2:ℝ)^n := by
  have h : ∀ᶠ R in atTop, ∀ k ∈ Finset.range n,
      (∑ i, ‖coeff n c R i * (-speed n R i)^k‖) ≤ (1/2:ℝ)^n :=
    (eventually_all_finset _).mpr fun k hk =>
      (block_small (Finset.mem_range.mp hk) c).eventually
        (ge_mem_nhds (by positivity))
  obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop (0:ℝ)).and h).exists
  exact ⟨R,hR,fun k hk => h k (Finset.mem_range.mpr hk)⟩

end NavierStokes.Whitney
