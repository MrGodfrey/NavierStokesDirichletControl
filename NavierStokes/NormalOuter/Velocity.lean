module

public import NavierStokes.NormalOuter.Residual
public import NavierStokes.BoundaryLocal.BodyDerivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Spatial jets of the normal outer field and its bounded part -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

variable {x : Point d} {t : ℝ}

theorem jet_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {y : E}
    (h : JetBound (k+1) f y B) : JetBound k (fderiv ℝ f) y B := by
  intro i hi
  rw [norm_iteratedFDeriv_fderiv]
  exact h _ (Nat.succ_le_succ hi)

theorem Profile.run_space (h : Profile D J k B A) (δ t : ℝ) (hx : x ∈ closure D.carrier) :
    JetBound k (sectionAt (run δ A) t) x B :=
  JetBound.space (slice_smooth h.smooth (t/δ^2)) (h.bound (t/δ^2) (t,x) hx)

def regular (δ : ℝ) (L W H : ℝ → SpaceTime d → Point d) :=
  (δ*Real.sqrt δ) • run δ L + δ • run δ W + (δ*Real.sqrt δ) • run δ H

theorem velocity_eq (δ : ℝ) (A L W H : ℝ → SpaceTime d → Point d) :
    velocity δ A L W H = (Real.sqrt δ)⁻¹ • run δ A + regular δ L W H := by
  unfold velocity harmonicPart regular
  simp only [add_assoc]

namespace Data

variable (h : Data D J k M B U A L W H πA πL πW q)
include h

theorem regular_smooth (δ : ℝ) : ContDiff ℝ ∞ (regular δ L W H) :=
  (((run_smooth h.linear.smooth δ).const_smul (δ*Real.sqrt δ)).add
    ((run_smooth h.higher.smooth δ).const_smul δ)).add
    ((run_smooth h.correction.smooth δ).const_smul (δ*Real.sqrt δ))

theorem regular_space (hM : 0 ≤ M) (hB : B ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1)
    (t : ℝ) (hx : x ∈ closure D.carrier) :
    JetBound (k+2) (sectionAt (regular δ L W H) t) x (3*M*B*δ) := by
  have hs {F} (hf : Profile D J (k+2) (M*B) F) {r : ℝ} (hr : r ∈ Icc 0 δ) :
      ContDiff ℝ ∞ (r • sectionAt (run δ F) t) ∧
        JetBound (k+2) (r • sectionAt (run δ F) t) x (δ*(M*B)) := by
    have hg := section_smooth (run_smooth hf.smooth δ) t
    refine ⟨hg.const_smul r,(jet_scale hg.contDiffAt (hf.run_space δ t hx) r).mono ?_⟩
    rw [Real.norm_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hM hB.1)
  have hd : δ*Real.sqrt δ ∈ Icc 0 δ :=
    ⟨mul_nonneg hδ.1 (Real.sqrt_nonneg _),mul_le_of_le_one_right hδ.1
      (Real.sqrt_le_one.mpr hδ.2)⟩
  have hW := h.higher.toProfile.mono (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hB.1 hB.2 (by decide)) hM)
  obtain ⟨hl,hl'⟩ := hs h.linear.toProfile hd
  obtain ⟨hw,hw'⟩ := hs hW (r := δ) ⟨hδ.1,le_rfl⟩
  obtain ⟨hh,hh'⟩ := hs h.correction.toProfile hd
  exact (((hl'.add hw' hl.contDiffAt hw.contDiffAt).add hh'
    (hl.add hw).contDiffAt hh.contDiffAt)).mono (le_of_eq (by ring))

theorem velocity_space (hM : 0 ≤ M) (hB : B ∈ Icc 0 1) (hδ : δ ∈ Ioc 0 1)
    (t : ℝ) (hx : x ∈ closure D.carrier) :
    JetBound (k+2) (sectionAt (velocity δ A L W H) t) x (4*M*B*(Real.sqrt δ)⁻¹) := by
  have hs := section_smooth (run_smooth h.leading.smooth δ) t
  have hreg := h.regular_space hM hB (Ioc_subset_Icc_self hδ) t hx
  have hh := (jet_scale hs.contDiffAt (h.leading.toProfile.run_space δ t hx)
    (Real.sqrt δ)⁻¹).add hreg (hs.const_smul (Real.sqrt δ)⁻¹).contDiffAt
      (section_smooth (h.regular_smooth δ) t).contDiffAt
  rw [velocity_eq]
  apply hh.mono
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg δ))]
  have hd := hδ.2.trans ((one_le_inv₀ (Real.sqrt_pos.mpr hδ.1)).mpr
    (Real.sqrt_le_one.mpr hδ.2))
  have hb := hB.1
  linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 3*M*B)]

theorem velocity_gradient (hM : 0 ≤ M) (hB : B ∈ Icc 0 1) (hδ : δ ∈ Ioc 0 1)
    (t : ℝ) (hx : x ∈ closure D.carrier) :
    ‖fderiv ℝ (sectionAt (velocity δ A L W H) t) x -
      (Real.sqrt δ)⁻¹ • fderiv ℝ (sectionAt (run δ A) t) x‖ ≤ 3*M*B*δ := by
  have hs := section_smooth (run_smooth h.leading.smooth δ) t
  have hr := section_smooth (h.regular_smooth δ) t
  rw [velocity_eq]
  change ‖fderiv ℝ ((Real.sqrt δ)⁻¹ • sectionAt (run δ A) t +
    sectionAt (regular δ L W H) t) x - _‖ ≤ _
  erw [fderiv_add ((hs.differentiable (by simp) x).const_smul (Real.sqrt δ)⁻¹)
    (hr.differentiable (by simp) x),fderiv_const_smul (hs.differentiable (by simp) x),
    add_sub_cancel_left]
  exact (jet_diff (h.regular_space hM hB (Ioc_subset_Icc_self hδ) t hx)).base

end Data

end NavierStokes.NormalOuter
