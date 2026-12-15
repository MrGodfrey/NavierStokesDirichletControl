module

public import NavierStokes.Observability.PressureLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Weights for the local pressure argument

Truncate the local observation weight at level R by multiplying by
1 − q/R. Both endpoints of the truncated interval then contribute
exactly zero in integration by parts, irrespective of the pressure
outside compact time intervals.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {L r s l t R : ℝ}

/-- Local pressure observation weight. -/
def pW (L r : ℝ) := r^2 * Real.exp (-2*A L r 1)

/-- Regularity weight on the whole domain. -/
def pQ (L r : ℝ) := Real.exp (-2*A L r 0) / r^2

/-- Vanishes exactly at r = R for positive r. -/
def pClip (L r R : ℝ) := pW L r * (1-r/R)

/-- Its time derivative at r = q and u = q'. -/
def pSlope (L r R u : ℝ) :=
  u * r * Real.exp (-2*A L r 1) * ((2-2*r*numerator L 1) * (1-r/R) - r/R)

theorem pClip_deriv (L R s : ℝ) (ht : t ∈ Ioo 0 l) :
    HasDerivAt (fun v => pClip L (q s l v) R)
      (pSlope L (q s l t) R (q₁ s l t)) t := by
  have hq := q_deriv s ht
  have ha := ((hq.mul_const (numerator L 1)).const_mul (-2)).exp
  have he := ((hq.pow 2).mul ha).mul ((hq.div_const R).const_sub 1)
  convert he using 1
  · rfl
  simp only [pSlope,A,numerator,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,Pi.mul_apply]
  ring

theorem q₁_coarse (hs : l^4+l^8 ≤ s) (ht : t ∈ Ioo 0 l) :
    |q₁ s l t| ≤ 4*(q s l t)^2 := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,← pow_mul]
  exact (q₁_bound hs ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_q hs ht) (by decide)) (by norm_num))

theorem pClip_nonneg (L : ℝ) (hr : 1 ≤ r) (hR : r ≤ R) : 0 ≤ pClip L r R := by
  have h := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le (hr.trans hR))).mpr hR)
  exact mul_nonneg (by unfold pW; positivity) h

theorem pClip_lower (L : ℝ) (hr : 1 ≤ r) (hR : 2*r ≤ R) :
    pW L r / 2 ≤ pClip L r R := by
  have h : 1/2 ≤ 1-r/R := by
    have h₁ : r/R ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < R)).mpr (by linarith)
    linarith
  rw [pClip,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h (by unfold pW; positivity)

/-- Uniform coefficient for both the multiplier and its time derivative. -/
def clipConst (L : ℝ) := 1 + 4 * (3 + 2 * |numerator L 1|)

theorem pClip_abs (L : ℝ) (hr : 1 ≤ r) (hR : r ≤ R) {u : ℝ} (hu : |u| ≤ 4*r^2) :
    |pClip L r R| + |pSlope L r R u| ≤ clipConst L * r^4 * Real.exp (-2*A L r 1) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hR₀ := hr₀.trans_le hR
  have h₀ : 0 ≤ r/R := by positivity
  have h₁ := (div_le_one hR₀).mpr hR
  have h₂ : |1-r/R| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₃ : |2-2*r*numerator L 1| ≤ 2+2*r*|numerator L 1| := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*r),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h₄ : |(2-2*r*numerator L 1)*(1-r/R) - r/R| ≤ (3+2*|numerator L 1|)*r := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg h₀]
    have hh := mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity)
    linarith only [hh,h₁,hr]
  have h₅ : |pClip L r R| ≤ r^4 * Real.exp (-2*A L r 1) := by
    rw [abs_of_nonneg (pClip_nonneg L hr hR)]
    exact (mul_le_of_le_one_right (by unfold pW; positivity) (sub_le_self 1 h₀)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide)) (Real.exp_pos _).le)
  have h₆ : |pSlope L r R u| ≤
      4*r^2*r*Real.exp (-2*A L r 1) * ((3+2*|numerator L 1|)*r) := by
    simp only [pSlope,abs_mul,abs_of_pos hr₀,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hr₀.le)
      (Real.exp_pos _).le) h₄ (abs_nonneg _) (by positivity)
  exact (add_le_add h₅ h₆).trans_eq (by unfold clipConst; ring)

/-- The squared observation multiplier and its derivative are bounded
by the wall weight, with no dependence on the truncation parameter. -/
theorem pClip_bound_sq (hL : 8 ≤ L) (hr : 1 ≤ r) (hR : r ≤ R)
    {u : ℝ} (hu : |u| ≤ 4*r^2) :
    (|pClip L r R| + |pSlope L r R u|)^2 ≤
      (clipConst L)^2 * bound L 10 * pQ L r := by
  have hr₀ := zero_lt_one.trans_le hr
  have he : -4*A L r 1 + 2*A L r 0 ≤ -r := by
    linarith only [hr,observation_gap hL hr₀.le,
      (A_bounds hL hr₀.le (left_mem_Icc.mpr zero_le_one)).1]
  have hm := exp_power_bound hL hr₀.le (left_mem_Icc.mpr zero_le_one) he 10
  have hn : Real.exp (-4*A L r 1 + 2*A L r 0) * r^10 ≤ bound L 10 :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr₀.le (X_bounds hL hr₀.le (left_mem_Icc.mpr zero_le_one)).1 10)
        (Real.exp_pos _).le) hm
  have hq : 0 ≤ pQ L r := by unfold pQ; positivity
  refine (pow_le_pow_left₀ (by positivity) (pClip_abs L hr hR hu) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (sq_nonneg (clipConst L))) hq)
  unfold pQ
  rw [mul_pow,mul_pow,← pow_mul,sq (Real.exp _),← Real.exp_add]
  rw [show -4*A L r 1 + 2*A L r 0 =
    (-2*A L r 1 + -2*A L r 1) - (-2*A L r 0) by ring,Real.exp_sub]
  exact le_of_eq (by field_simp)

/-- Time-independent coefficient for the local velocity observation. -/
def clipCost (L C : ℝ) := (clipConst L)^2 * bound L 10 * C

theorem clipCost_nonneg (L : ℝ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ clipCost L C := by
  unfold clipCost bound
  positivity

theorem pClip_control (hL : 8 ≤ L) (hr : 1 ≤ r) (hR : r ≤ R)
    {u C G J J' E K V : ℝ} (hu : |u| ≤ 4*r^2) (hC : 0 ≤ C) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hJ : |J| ≤ E) (hG : G + J' ≤ E) (hE : E^2 ≤ C * V * K) :
    pClip L r R * G + (pClip L r R * J' + pSlope L r R u * J) ≤
      pQ L r * K + clipCost L C * V := by
  have hc := pClip_nonneg L hr hR
  have hn := clipCost_nonneg L hC
  have hq : 0 ≤ pQ L r := by unfold pQ; positivity
  have ha : pSlope L r R u * J ≤ |pSlope L r R u| * E := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
  refine le_trans (b := (|pClip L r R| + |pSlope L r R u|)*E) ?_ ?_
  · rw [abs_of_nonneg hc]
    linarith only [ha,mul_le_mul_of_nonneg_left hG hc]
  have hb := mul_le_mul (pClip_bound_sq hL hr hR hu) hE (sq_nonneg E)
    (by unfold bound; positivity)
  have hd := sq_nonneg (pQ L r * K - clipCost L C * V)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow]
  have hs := sq_nonneg (pQ L r * K + clipCost L C * V)
  unfold clipCost at hd hs ⊢
  linarith only [hb,hd,hs]

end NavierStokes.Observability.Heat
