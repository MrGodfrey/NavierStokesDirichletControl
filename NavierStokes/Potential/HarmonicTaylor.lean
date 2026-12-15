module

public import NavierStokes.Potential.HarmonicGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An elementary uniqueness estimate on a segment

Cauchy's mean value theorem supplies a remainder bound for a tower of
derivatives that all vanish at the left endpoint. The harmonic derivative
bounds grow like n^n, which is absorbed by the factorial on a short segment.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace NavierStokes.Potential

variable {u : ℕ → ℝ → ℝ} {M A : ℝ}

theorem tower_estimate (hd : ∀ k t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (u k) (u (k+1) t) t)
    (hz : ∀ k, u k 0 = 0) (n k : ℕ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |u (k+n) t| ≤ M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |u k t| ≤ M * t ^ n / n.factorial := by
  induction n generalizing k t with
  | zero => simpa using h t ht
  | succ n ih =>
    rcases ht.1.eq_or_lt with he | hp
    · subst t
      simp [hz]
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
    have hg (x : ℝ) : HasDerivAt (fun y => y ^ (n+1)) ((n+1 : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n+1) x
    obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (u k) (u (k+1)) hp
      (fun x hx => (hd k x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd k x (hsub (Ioo_subset_Icc_self hx)))
      (fun y => y ^ (n+1)) (fun y => (n+1 : ℝ) * y ^ n)
      (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
    have hxp : 0 < x := hx.1
    have hb := ih (k+1) (by rw [show k + 1 + n = k + (n+1) by omega]; exact h)
      x (hsub (Ioo_subset_Icc_self hx))
    simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, hz] at he
    have hq : |u k t| * ((n+1 : ℝ) * x ^ n) = t ^ (n+1) * |u (k+1) x| := by
      simpa only [abs_mul, abs_of_pos (show 0 < t ^ (n+1) by positivity),
        abs_of_pos (show 0 < (n+1 : ℝ) * x ^ n by positivity)] using congrArg abs he.symm
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    apply le_of_mul_le_mul_right _ (show 0 < (n+1 : ℝ) * x ^ n by positivity)
    rw [hq]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    field_simp

theorem tower_zero (hd : ∀ k t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (u k) (u (k+1) t) t)
    (hz : ∀ k, u k 0 = 0) (hM : 0 ≤ M) (hA : 0 ≤ A) (hs : A * Real.exp 1 < 1)
    (hb : ∀ n : ℕ, 0 < n → ∀ t ∈ Icc (0 : ℝ) 1, |u n t| ≤ M * (A * n) ^ n) :
    u 0 1 = 0 := by
  have ht := (tendsto_const_nhds (x := M) (f := atTop (α := ℕ))).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hA (Real.exp_pos 1).le) hs)
  rw [mul_zero] at ht
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h := tower_estimate hd hz n 0 (by rw [zero_add]; exact hb n hn)
    1 (right_mem_Icc.mpr zero_le_one)
  rw [one_pow, mul_one, mul_pow, mul_div_assoc, mul_div_assoc] at h
  have he := Real.pow_div_factorial_le_exp n (Nat.cast_nonneg n) n
  rw [show Real.exp n = Real.exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one]] at he
  exact h.trans (by rw [mul_pow]; gcongr)

end NavierStokes.Potential
