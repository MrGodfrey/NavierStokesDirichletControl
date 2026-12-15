module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! # Smooth parameters for a quadratic fixed point -/

@[expose] public section

open Set Filter
open scoped Topology ENat
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff
open ContinuousLinearMap

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {z x : X} {r : ℝ} {L : X →L[ℝ] X} {B : X →L[ℝ] X →L[ℝ] X}

private theorem invertible (hs : ‖L‖ + 4 * ‖B‖ * r ≤ 1/2) (hx : ‖x‖ ≤ 2*r) :
    IsInvertible (1 - (L + (B x + B.flip x))) := by
  have hn : ‖L + (B x + B.flip x)‖ < 1 := by
    have hf := B.flip.le_opNorm x
    rw [opNorm_flip] at hf
    linarith only [hs,mul_le_mul_of_nonneg_left hx (norm_nonneg B),
      norm_add_le L (B x + B.flip x),norm_add_le (B x) (B.flip x),B.le_opNorm x,hf]
  exact ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub _ hn),rfl⟩

theorem smooth_family {p : P} {F : P × X → X}
    (hf : ContDiffAt ℝ ∞ F (p,x))
    (he : ∀ y, F (p,y) = y - (z + L y + B y y))
    (hs : ‖L‖ + 4 * ‖B‖ * r ≤ 1/2) (hx : ‖x‖ ≤ 2*r) (h : x = z + L x + B x x) :
    ∃ φ : P → X, φ p = x ∧ ContDiffAt ℝ ∞ φ p ∧
      ∀ᶠ v in 𝓝 (p,x), F v = 0 ↔ φ v.1 = v.2 := by
  have hd : HasFDerivAt (fun y => (p,y)) (inr ℝ P X) x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  have h₁ := (hf.differentiableAt (by simp)).hasFDerivAt.comp x hd
  have h₂ := (hasFDerivAt_id (𝕜 := ℝ) x).sub
    ((L.hasFDerivAt.const_add z).add (B.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)))
  have hi : IsInvertible (fderiv ℝ F (p,x) ∘L inr ℝ P X) := by
    rw [show F ∘ (fun y => (p,y)) = fun y => y - (z + L y + B y y) from funext he] at h₁
    rw [h₁.unique h₂]
    exact invertible hs hx
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨_,hf.implicitFunction_apply_self hn hi,hf.contDiffAt_implicitFunction hn hi,?_⟩
  have hzero : F (p,x) = 0 := (he x).trans (sub_eq_zero.mpr h)
  simpa only [hzero] using hf.eventually_apply_eq_iff_implicitFunction hn hi

theorem smooth_rescale (G : X →L[ℝ] X)
    (hs : ‖L‖ + 4 * ‖B‖ * r ≤ 1/2) (hx : ‖x‖ ≤ 2*r) (h : x = z + L x + B x x) :
    ∃ φ : ℝ → X, φ 1 = x ∧ ContDiffAt ℝ ∞ φ 1 ∧
      ∀ᶠ c in 𝓝 (1 : ℝ), φ c = z + c • (L (φ c) + B (φ c) (φ c)) + (1-c) • G (φ c) := by
  let F := fun p : ℝ × X => p.2 -
    (z + p.1 • (L p.2 + B p.2 p.2) + (1-p.1) • G p.2)
  have hf : ContDiffAt ℝ ∞ F (1,x) := by unfold F; fun_prop
  obtain ⟨φ,hφ,hc,he⟩ := smooth_family hf (fun y => by simp [F,add_assoc]) hs hx h
  refine ⟨φ,hφ,hc,?_⟩
  have ht : Tendsto (fun c => (c,φ c)) (𝓝 1) (𝓝 (1,x)) :=
    hφ ▸ tendsto_id.prodMk_nhds hc.continuousAt
  filter_upwards [ht.eventually he] with c hce
  exact sub_eq_zero.mp (hce.mpr rfl)

theorem smooth_data {s : X → X}
    (hs : ‖L‖ + 4 * ‖B‖ * r ≤ 1/2) (hx : ‖s z‖ ≤ 2*r) (hc : ContinuousAt s z)
    (h : ∀ᶠ y in 𝓝 z, s y = y + L (s y) + B (s y) (s y)) :
    ContDiffAt ℝ ∞ s z := by
  let F := fun p : X × X => p.2 - (p.1 + L p.2 + B p.2 p.2)
  have hf : ContDiffAt ℝ ∞ F (z,s z) := by unfold F; fun_prop
  obtain ⟨φ,_,hφ,he⟩ := smooth_family hf (fun y => rfl) hs hx h.self_of_nhds
  have ht : Tendsto (fun c => (c,s c)) (𝓝 z) (𝓝 (z,s z)) := tendsto_id.prodMk_nhds hc
  apply hφ.congr_of_eventuallyEq
  filter_upwards [ht.eventually he,h] with c hce hh
  exact (hce.mp (sub_eq_zero.mpr hh)).symm

end NavierStokes.Strong
