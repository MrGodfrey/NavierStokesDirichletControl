module

public import NavierStokes.Spaces.ExtensionFour
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.Positivity

/-!
# Unrestricted H¹ to L⁶ estimate in dimensions two and three

Use the L¹ Sobolev bound on the fourth power of the norm. The derivative
has a cubic factor in L², which can be absorbed after Hölder.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff NNReal ENNReal Topology

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exponent_three_halves (hd : d = 2 ∨ d = 3) :
    ∃ p : ℝ≥0, NNReal.HolderConjugate d p ∧ 3/2 ≤ p := by
  rcases hd with rfl | rfl
  · exact ⟨2,by norm_num [← NNReal.holderConjugate_coe_iff,Real.holderConjugate_iff],
      by rw [← NNReal.coe_le_coe]; norm_num⟩
  · exact ⟨3/2,by norm_num [← NNReal.holderConjugate_coe_iff,Real.holderConjugate_iff], le_rfl⟩

theorem sobolev_three_halves (hd : d = 2 ∨ d = 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Point d → ℝ, ContDiff ℝ 1 u →
      eLpNorm u ((3/2 : ℝ≥0) : ℝ≥0∞) D.bulk ≤ C *
        (eLpNorm u 1 D.bulk + eLpNorm (fderiv ℝ u) 1 D.bulk) := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> simp⟩
  obtain ⟨p,hp,hq⟩ := exponent_three_halves hd
  obtain ⟨C,hC⟩ := D.sobolev_one_unrestricted ℝ
  let r : ℝ≥0 := 3/2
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

private theorem fourth_field {u : Point d → E} (hu : AEStronglyMeasurable u D.bulk) :
    eLpNorm (fun x => ‖u x‖ ^ (4 : ℝ)) 1 D.bulk ≤
      eLpNorm u 6 D.bulk ^ 3 * eLpNorm u 2 D.bulk := by
  let w := fun x => ‖u x‖ ^ (3 : ℝ)
  refine (eLpNorm_mono_ae (g := w • u)
    ((continuous_norm.rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 4))).comp_aestronglyMeasurable hu) ?_).trans ?_
  · filter_upwards with x
    simp only [Pi.smul_apply',w,norm_smul,Real.rpow_ofNat,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    rw [pow_succ]
  · refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (by simp)).trans_eq ?_
    unfold w
    rw [eLpNorm_norm_rpow u hu (by norm_num),
      ENNReal.rpow_ofNat,show (2 : ℝ≥0∞) * ENNReal.ofReal 3 = 6 by norm_num]

private theorem fourth_deriv {u : Point d → E} (hu : ContDiff ℝ 1 u) :
    eLpNorm (fderiv ℝ (fun x => ‖u x‖ ^ (4 : ℝ))) 1 D.bulk ≤
      4 * eLpNorm u 6 D.bulk ^ 3 * eLpNorm (fderiv ℝ u) 2 D.bulk := by
  let w := fun x => ‖u x‖ ^ ((4 : ℝ)-1)
  have h : (1 : ℝ) < 4 := by norm_num
  refine (eLpNorm_mono_ae (g := ((4 : ℝ) • w) • fderiv ℝ u)
    ((hu.norm_rpow h).continuous_fderiv one_ne_zero).aestronglyMeasurable ?_).trans ?_
  · filter_upwards with x
    simp only [Pi.smul_apply',Pi.smul_apply,w,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact norm_fderiv_norm_rpow_le (hu.differentiable one_ne_zero) h
  · refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (by simp)).trans_eq ?_
    rw [eLpNorm_const_smul (4 : ℝ) w,← ofReal_norm]
    unfold w
    rw [eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable (by norm_num)]
    norm_num

private theorem cancel_fourth {a b c C : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : a ^ 4 ≤ C * (a ^ 3 * b + 4 * a ^ 3 * c)) : a ≤ C * (b + 4 * c) := by
  by_cases hz : a = 0
  · simp [hz]
  rw [pow_succ, mul_comm 4, mul_assoc (a^3) 4, ← mul_add, mul_left_comm C] at h
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ hz) (ENNReal.pow_ne_top ha)).mp h

theorem sobolev_six_smooth_unrestricted (hd : d = 2 ∨ d = 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Point d → E, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u 6 D.bulk ≤ C * (eLpNorm u 2 D.bulk + 4 * eLpNorm (fderiv ℝ u) 2 D.bulk) := by
  obtain ⟨C,hC,H⟩ := D.sobolev_three_halves hd
  refine ⟨C,hC,?_⟩
  intro u hu hc
  have he := H _ (hu.norm_rpow (by norm_num : (1 : ℝ) < 4))
  have h6 : ((3/2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal 4 = 6 := by
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable (by norm_num),h6,
    ENNReal.rpow_ofNat] at he
  exact cancel_fourth (hu.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top
    (he.trans (mul_le_mul_right (add_le_add (fourth_field D hu.continuous.aestronglyMeasurable) (fourth_deriv D hu)) _))


theorem sobolev_six_on_smoothJets (D : Domain d) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hd : d = 2 ∨ d = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D.smoothJets E, eLpNorm z.fst 6 D.bulk ≤ ENNReal.ofReal (C * ‖z‖) := by
  obtain ⟨C,hC,H⟩ := D.sobolev_six_smooth_unrestricted (E := E) hd
  refine ⟨C.toReal * (1+4),by positivity,?_⟩
  rintro z ⟨u,hu,hc⟩
  have h₀ : eLpNorm u 2 D.bulk ≤ ENNReal.ofReal ‖z‖ := by
    rw [← eLpNorm_congr_ae hu.2.1,← Lp.eNorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (WithLp.norm_fst_le (α := D.Bulk E) z)
  rw [eLpNorm_congr_ae hu.2.1]
  refine (H u (hu.1.of_le (by simp)) hc).trans ?_
  refine (mul_le_mul_right (add_le_add h₀ (mul_le_mul_right hu.fderiv_bound 4)) C).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hC, ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat,mul_assoc,add_mul,one_mul]


theorem sobolev_six_H1 (D : Domain d) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hd : d = 2 ∨ d = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : D.gradientGraph E,
      eLpNorm z.val.fst 6 D.bulk ≤ ENNReal.ofReal (C * ‖z‖) := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> simp⟩
  obtain ⟨C,hC,H⟩ := D.sobolev_six_on_smoothJets E hd
  refine ⟨C,hC,?_⟩
  intro z
  have hz : z.val ∈ closure (D.smoothJets E : Set (D.Jet E)) := by
    rw [D.closure_smoothJets]
    exact z.property
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have hv : Tendsto (fun n => (w n).fst) atTop (𝓝 z.val.fst) :=
    ((WithLp.continuous_fst _ _ _).tendsto z.val).comp ht
  obtain ⟨k,hk,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have he : Tendsto (fun n => ENNReal.ofReal (C * ‖w (k n)‖)) atTop
      (𝓝 (ENNReal.ofReal (C * ‖z‖))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.mul (ht.comp hk.tendsto_atTop).norm)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n => ⇑(w (k n)).fst)
    (fun _ => Lp.aestronglyMeasurable _) z.val.fst (Lp.aestronglyMeasurable _) ha).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall fun n => H _ (hw (k n)))).trans_eq he.liminf_eq


theorem eLpNorm_four_le_six_two {u : Point d → E} (hu : AEStronglyMeasurable u D.bulk) :
    eLpNorm u 4 D.bulk ^ 4 ≤ eLpNorm u 6 D.bulk ^ 3 * eLpNorm u 2 D.bulk := by
  have h := D.fourth_field hu
  rw [eLpNorm_norm_rpow u hu (by norm_num), ENNReal.rpow_ofNat,
    show (1 : ℝ≥0∞) * ENNReal.ofReal 4 = 4 by norm_num] at h
  exact h

noncomputable def sobolevSixConst (hd : d = 2 ∨ d = 3) : ℝ :=
  (D.sobolev_six_H1 (Point d) hd).choose

theorem sobolevSixConst_nonneg (hd : d = 2 ∨ d = 3) :
    0 ≤ D.sobolevSixConst hd := (D.sobolev_six_H1 (Point d) hd).choose_spec.1

theorem sobolevSixConst_bound (hd : d = 2 ∨ d = 3) (z : D.gradientGraph (Point d)) :
    eLpNorm z.val.fst 6 D.bulk ≤ ENNReal.ofReal (D.sobolevSixConst hd * ‖z‖) :=
  (D.sobolev_six_H1 (Point d) hd).choose_spec.2 z

end NavierStokes.Domain
