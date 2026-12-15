module

public import NavierStokes.Spaces.WhitneyWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single sequence of reflection weights matching every moment -/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace NavierStokes.Whitney

def adjust (n : ℕ) (y : ℝ) : ℝ := y / ((-1:ℝ)^n * (poly n).eval (2^n))

def scale (n : ℕ) (y : ℝ) : ℝ := (exists_scale n (adjust n y)).choose

def moment (n : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  ∑ i, coeff n (adjust n y) (scale n y) i * (-speed n (scale n y) i)^k

theorem scale_pos (n : ℕ) (y : ℝ) : 0 < scale n y :=
  (exists_scale n (adjust n y)).choose_spec.1

theorem moment_self (n : ℕ) (y : ℝ) : moment n y n = y := by
  have h := (scale_pos n y).ne'
  have h₁ := poly_ne n
  rw [moment,block_sum,show -scale n y = (-1:ℝ) * scale n y by ring,mul_pow,adjust]
  field_simp

theorem moment_zero {n k : ℕ} (h : k < n) (y : ℝ) : moment n y k = 0 := by
  rw [moment,block_sum,poly_zero h,mul_zero]

def deficit : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, k => deficit n k - moment n (deficit n n) k

theorem deficit_zero {n k : ℕ} (h : k < n) : deficit n k = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [deficit]
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with h'|h'
    · subst k
      rw [moment_self,sub_self]
    · rw [moment_zero h',ih h',sub_zero]

theorem moment_partial (m k : ℕ) :
    ∑ n ∈ Finset.range m, moment n (deficit n n) k = 1 - deficit m k := by
  induction m with
  | zero => simp [deficit]
  | succ m ih => rw [Finset.sum_range_succ,ih,deficit];ring

abbrev Idx := Σ n, Index n

def dilation (i : Idx) : ℝ := -speed i.1 (scale i.1 (deficit i.1 i.1)) i.2

def weight (k : ℕ) (i : Idx) : ℝ :=
  coeff i.1 (adjust i.1 (deficit i.1 i.1)) (scale i.1 (deficit i.1 i.1)) i.2 * (dilation i)^k

theorem dilation_neg (i : Idx) : dilation i < 0 :=
  neg_neg_of_pos (mul_pos (scale_pos _ _) (by positivity))

theorem weight_succ (k : ℕ) (i : Idx) :
    weight (k+1) i = weight k i * dilation i := by
  rw [weight,weight,pow_succ,mul_assoc]

theorem weight_norm_summable (k : ℕ) : Summable (fun i => ‖weight k i‖) := by
  rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [Real.norm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _)),tsum_fintype]
  exact (exists_scale n (adjust n (deficit n n))).choose_spec.2 k hn

theorem weight_summable (k : ℕ) : Summable (weight k) :=
  (weight_norm_summable k).of_norm

theorem weight_sum (k : ℕ) : ∑' i, weight k i = 1 := by
  have h := weight_summable k
  rw [h.tsum_sigma]
  have he (n : ℕ) : ∑' i : Index n, weight k ⟨n,i⟩ = moment n (deficit n n) k := by
    rw [tsum_fintype]
    rfl
  simp_rw [he]
  have hs := h.sigma
  simp_rw [he] at hs
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop k] with n hn
      rw [moment_partial,deficit_zero hn,sub_zero]))

end NavierStokes.Whitney
