module

public import NavierStokes.Spaces.ExtensionOne
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.Positivity

/-!
# The L⁴ estimate for smooth fields, without boundary restrictions

In either dimension the critical L¹ exponent is at least 4/3. Apply
the L¹ estimate to the cube of the norm and cancel two L⁴ factors.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exponent_four_thirds (hd : d = 2 ∨ d = 3) :
    ∃ p : ℝ≥0, NNReal.HolderConjugate d p ∧ 4/3 ≤ p := by
  rcases hd with rfl | rfl
  · exact ⟨2,by norm_num [← NNReal.holderConjugate_coe_iff,Real.holderConjugate_iff],
      by rw [← NNReal.coe_le_coe]; norm_num⟩
  · exact ⟨3/2,by norm_num [← NNReal.holderConjugate_coe_iff,Real.holderConjugate_iff],
      by rw [← NNReal.coe_le_coe]; norm_num⟩

theorem sobolev_four_thirds (hd : d = 2 ∨ d = 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Point d → ℝ, ContDiff ℝ 1 u →
      eLpNorm u ((4/3 : ℝ≥0) : ℝ≥0∞) D.bulk ≤ C *
        (eLpNorm u 1 D.bulk + eLpNorm (fderiv ℝ u) 1 D.bulk) := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> simp⟩
  obtain ⟨p,hp,hq⟩ := exponent_four_thirds hd
  obtain ⟨C,hC⟩ := D.sobolev_one_unrestricted ℝ
  let r : ℝ≥0 := 4/3
  have hr : 0 < r := by unfold r; positivity
  have hv : D.bulk univ ≠ ⊤ := by
    rw [bulk,Measure.restrict_apply_univ]
    exact ((measure_mono subset_closure).trans_lt D.compact_closure.measure_lt_top).ne
  let a := 1/(r : ℝ) - 1/(p : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr (one_div_le_one_div_of_le hr (show (r : ℝ) ≤ p from hq))
  refine ⟨C * D.bulk univ ^ a,ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_lt_top_of_nonneg ha hv).ne,?_⟩
  intro u hu
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (ENNReal.coe_le_coe.mpr hq) (ENNReal.coe_pos.mpr hr)).trans ?_
  rw [ENNReal.coe_toReal, ENNReal.coe_toReal,mul_right_comm (C : ℝ≥0∞)]
  exact mul_le_mul_left (hC hp u hu) _

private theorem cube_field {u : Point d → E} (hu : ContDiff ℝ 1 u) :
    eLpNorm (fun x => ‖u x‖ ^ (3 : ℝ)) 1 D.bulk ≤
      eLpNorm u 4 D.bulk ^ 2 * eLpNorm u 2 D.bulk := by
  let w := fun x => ‖u x‖ ^ (2 : ℝ)
  refine (eLpNorm_mono_ae (g := w • u)
    (hu.norm_rpow (by norm_num : (1 : ℝ) < 3)).continuous.aestronglyMeasurable ?_).trans ?_
  · filter_upwards with x
    simp only [Pi.smul_apply',w,norm_smul,Real.rpow_ofNat,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    rw [pow_succ]
  · refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (by simp)).trans_eq ?_
    unfold w
    rw [eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable (by norm_num),
      ENNReal.rpow_two,show (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 by norm_num]

private theorem cube_deriv {u : Point d → E} (hu : ContDiff ℝ 1 u) :
    eLpNorm (fderiv ℝ (fun x => ‖u x‖ ^ (3 : ℝ))) 1 D.bulk ≤
      3 * eLpNorm u 4 D.bulk ^ 2 * eLpNorm (fderiv ℝ u) 2 D.bulk := by
  let w := fun x => ‖u x‖ ^ ((3 : ℝ)-1)
  have h : (1 : ℝ) < 3 := by norm_num
  refine (eLpNorm_mono_ae (g := ((3 : ℝ) • w) • fderiv ℝ u)
    ((hu.norm_rpow h).continuous_fderiv one_ne_zero).aestronglyMeasurable ?_).trans ?_
  · filter_upwards with x
    simp only [Pi.smul_apply',Pi.smul_apply,w,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact norm_fderiv_norm_rpow_le (hu.differentiable one_ne_zero) h
  · refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (by simp)).trans_eq ?_
    rw [eLpNorm_const_smul (3 : ℝ) w,← ofReal_norm]
    unfold w
    rw [eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable (by norm_num)]
    norm_num

private theorem cancel_cube {a b c C : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : a ^ 3 ≤ C * (a ^ 2 * b + 3 * a ^ 2 * c)) : a ≤ C * (b + 3 * c) := by
  by_cases hz : a = 0
  · simp [hz]
  rw [pow_succ, mul_comm 3, mul_assoc (a^2) 3, ← mul_add, mul_left_comm C] at h
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ hz) (ENNReal.pow_ne_top ha)).mp h

theorem sobolev_four_smooth_unrestricted (hd : d = 2 ∨ d = 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Point d → E, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u 4 D.bulk ≤ C * (eLpNorm u 2 D.bulk + 3 * eLpNorm (fderiv ℝ u) 2 D.bulk) := by
  obtain ⟨C,hC,H⟩ := D.sobolev_four_thirds hd
  refine ⟨C,hC,?_⟩
  intro u hu hc
  have he := H _ (hu.norm_rpow (by norm_num : (1 : ℝ) < 3))
  have h4 : ((4/3 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal 3 = 4 := by
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable (by norm_num),h4,
    ENNReal.rpow_ofNat] at he
  exact cancel_cube (hu.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top
    (he.trans (mul_le_mul_right (add_le_add (cube_field D hu) (cube_deriv D hu)) _))

end NavierStokes.Domain
