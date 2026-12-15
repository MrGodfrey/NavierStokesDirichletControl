module

public import NavierStokes.BoundaryLocal.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A two-window estimate by duality, with no derivative loss in the cutoff -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Boundary

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b h σ R S M : ℝ} {x y : V} {d e r Y : ℝ → H}
    {w u q : ℝ → V} {B C : ℝ → V →L[ℝ] H}

def Boundary.correction (a h σ : ℝ) (Y : ℝ → H) (t : ℝ) : H :=
  -deriv (cutoff a h σ) t • Y t

omit [CompleteSpace H] in
theorem Boundary.correction_continuous (hY : ContinuousOn Y (Icc a b)) :
    ContinuousOn (correction a h σ Y) (Icc a b) :=
  (((cutoff_smooth a h σ).of_le (by simp : ∞+1 ≤ ∞)).deriv'.continuous.neg.continuousOn).smul hY

theorem Dual.correction_bound (Hdu : Dual i a b B C) (hσ : 0 < σ) (hs : σ ≤ h/12)
    (hb : a+7*h/8 ≤ b)
    (hw : Solution i B a b x 0 w d) (hu : Solution i C a b y 0 u e)
    (hq : Solution i B a b x (correction a h σ Y) q r)
    (hY : ContinuousOn Y (Icc a b)) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h₁ : ∀ t ∈ Icc (a+σ) (a+2*σ), ‖i (w t) - Y t‖ ≤ R)
    (h₂ : ∀ t ∈ Icc (a+3*h/4) (a+7*h/8), ‖Y t‖ ≤ S)
    (hm : ∀ t ∈ Icc a b, ‖i (u t)‖ ≤ M) :
    ⟪i (q b),i y⟫ ≤ (R+S)*M := by
  have hab : a ≤ b := by linarith
  let Z := fun t => i (u (reflect a b t))
  let L := ⟪i x,i (u b)⟫
  let A := deriv (ramp (a+σ) σ)
  let P := deriv (ramp (a+3*h/4) (h/8))
  have hh : 0 < h/8 := by linarith
  have hi : Integrable A (timeMeasure a b) :=
    (ramp_continuous _ _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj : Integrable P (timeMeasure a b) :=
    (ramp_continuous _ _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hz : ContinuousOn Z (Icc a b) := i.continuous.comp_continuousOn
    (hu.strong.continuous.comp (reflect_continuous _ _).continuousOn (fun _ ht => reflect_mem ht))
  have hg : Integrable (fun t => ⟪correction a h σ Y t,Z t⟫) (timeMeasure a b) :=
    ((correction_continuous hY).inner (𝕜 := ℝ) hz).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hle : ∀ᵐ t ∂timeMeasure a b, ⟪correction a h σ Y t,Z t⟫ ≤
      A t * (R*M-L) + P t * (S*M) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hm' : ‖Z t‖ ≤ M := hm _ (reflect_mem (Ioo_subset_Icc_self ht))
    have ha : A t * (L-⟪Y t,Z t⟫) ≤ A t * (R*M) := by
      by_cases h : t ∈ tsupport A
      · have he := ramp_deriv_support hσ h
        have hf : ⟪i (w t),Z t⟫ = L := Hdu.constant hab hw hu _ (Ioo_subset_Icc_self ht)
        rw [← hf,← inner_sub_left]
        exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
          (mul_le_mul (h₁ t ⟨he.1,by linarith [he.2]⟩) hm' (norm_nonneg _) hR))
          (ramp_nonneg hσ _ _)
      rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]
    have hp : P t * ⟪Y t,Z t⟫ ≤ P t * (S*M) := by
      by_cases h : t ∈ tsupport P
      · have he := ramp_deriv_support hh h
        exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
          (mul_le_mul (h₂ t ⟨he.1,by linarith [he.2]⟩) hm' (norm_nonneg _) hS))
          (ramp_nonneg hh _ _)
      rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]
    rw [correction,cutoff_derivative,real_inner_smul_left]
    change -(A t - P t) * ⟪Y t,Z t⟫ ≤ _
    linarith only [ha,hp]
  have he := integral_mono_ae hg ((hi.mul_const _).add (hj.mul_const _)) hle
  have hA : ∫ t, A t ∂timeMeasure a b = 1 := ramp_mass hσ (by linarith) (by linarith)
  have hP : ∫ t, P t ∂timeMeasure a b = 1 := ramp_mass hh (by linarith) (by linarith)
  simp only [Pi.add_apply] at he
  rw [integral_add (hi.mul_const _) (hj.mul_const _),integral_mul_const,integral_mul_const,hA,hP] at he
  rw [Hdu.pairing hab hq hu]
  change L + (∫ t, ⟪correction a h σ Y t,Z t⟫ ∂timeMeasure a b) ≤ _
  linarith only [he]

end NavierStokes.Linear
