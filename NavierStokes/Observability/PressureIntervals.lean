module

public import NavierStokes.Observability.PressureWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Symmetric truncation intervals and transfer of local estimates

Each compact interval in (0,l) lies in a symmetric interval on
which the truncated weight is nonnegative, with at least half of the
original weight retained on the initial compact interval.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {L r s l t a b δ R : ℝ}

theorem symmetric_level (hs : 0 ≤ s) (hδ : 0 < δ) (ht : t ∈ Icc δ (l-δ)) :
    q s l t ≤ q s l δ := by
  have hh : 0 < l-δ := lt_of_lt_of_le hδ (ht.1.trans ht.2)
  have he : δ*(l-δ) ≤ t*(l-t) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  exact div_le_div_of_nonneg_left hs (pow_pos (mul_pos hδ hh) 4)
    (pow_le_pow_left₀ (mul_pos hδ hh).le he 4)

theorem symmetric_interval (hs : 0 ≤ s) (hab : a ≤ b) (hi : Icc a b ⊆ Ioo 0 l) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ b ≤ l-δ ∧ ∀ t ∈ Icc a b, 2 * q s l t ≤ q s l δ := by
  have ha := (hi (left_mem_Icc.mpr hab)).1
  have hb := (hi (right_mem_Icc.mpr hab)).2
  have hl := (ha.trans_le hab).trans hb
  let δ := a*(l-b)/(2*l)
  have hδ : 0 < δ := div_pos (mul_pos ha (sub_pos.mpr hb)) (by positivity)
  have h₁ : δ ≤ a := (div_le_iff₀ (by positivity : 0 < 2*l)).mpr
    (by nlinarith [ha.trans_le hab])
  have h₂ : δ ≤ l-b := (div_le_iff₀ (by positivity : 0 < 2*l)).mpr
    (by nlinarith [mul_nonneg (sub_nonneg.mpr (hab.trans hb.le)) (sub_nonneg.mpr hb.le)])
  have h₃ : 2*δ*l = a*(l-b) := by unfold δ; field_simp
  refine ⟨δ,hδ,h₁,by linarith,?_⟩
  intro t ht
  have hd : 0 < δ*(l-δ) := mul_pos hδ (sub_pos.mpr (h₁.trans_lt (hab.trans_lt hb)))
  have he : 2*(δ*(l-δ)) ≤ t*(l-t) := by
    have h₄ := mul_le_mul ht.1 (sub_le_sub_left ht.2 l) (sub_nonneg.mpr hb.le) (hi ht).1.le
    linarith only [h₃,h₄,sq_nonneg δ]
  have h₅ : 2 * (δ*(l-δ))^4 ≤ (t*(l-t))^4 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 2*(δ*(l-δ)) by positivity) he 4
    rw [mul_pow 2] at h
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 2^4)
      (by positivity)) h
  unfold q
  rw [← mul_div_assoc,div_le_div_iff₀ (pow_pos (prod_pos (hi ht)) 4) (pow_pos hd 4)]
  linarith only [mul_le_mul_of_nonneg_left h₅ hs]

theorem pClip_ends (L s l δ : ℝ) (hδ : q s l δ ≠ 0) :
    pClip L (q s l δ) (q s l δ) = 0 ∧ pClip L (q s l (l-δ)) (q s l δ) = 0 := by
  have he : q s l (l-δ) = q s l δ := by
    rw [q,q,sub_sub_cancel,mul_comm (l-δ)]
  simp only [he,pClip,div_self hδ,sub_self,mul_zero,and_self]

theorem q_cont (s l : ℝ) : ContinuousOn (q s l) (Ioo 0 l) :=
  fun _ ht => (q_deriv s ht).continuousAt.continuousWithinAt

theorem pClip_cont (L R s l : ℝ) :
    ContinuousOn (fun t => pClip L (q s l t) R) (Ioo 0 l) :=
  fun _ ht => (pClip_deriv L R s ht).continuousAt.continuousWithinAt

theorem pSlope_cont (L R s l : ℝ) :
    ContinuousOn (fun t => pSlope L (q s l t) R (q₁ s l t)) (Ioo 0 l) := by
  have h := q_cont s l
  have h₁ : ContinuousOn (q₁ s l) (Ioo 0 l) :=
    fun _ ht => (q₁_deriv s ht).continuousAt.continuousWithinAt
  unfold pSlope A
  fun_prop

theorem pW_cont (L s l : ℝ) :
    ContinuousOn (fun t => pW L (q s l t)) (Ioo 0 l) := by
  have h := q_cont s l
  unfold pW A
  fun_prop


end NavierStokes.Observability.Heat
