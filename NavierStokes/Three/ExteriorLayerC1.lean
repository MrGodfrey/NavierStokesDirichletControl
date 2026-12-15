module

public import NavierStokes.Three.ExteriorLayer
public import NavierStokes.Layers.ComplexResponse

/-! # Simultaneous response families and the derivative of the first error -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Distributions

namespace NavierStokes.Three

open Domain Stress Stress.External.Rigid Layers

variable {D : Domain 3} {Q : Set (Point 3)} {T : D.TubeWidth}
  {ι J : Type} {B C κ δ : ℝ}

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth)

variable [Fintype J] {s t τ : ℝ} {c : FourierSum 3 J}

theorem one_response (hst : s < t) (j : ι × Bool) (c : FourierSum 3 J)
    (hc : ∀ l τ, ∀ x ∈ frontier D.carrier, ⟪D.normal x,c.F l τ x⟫ = 0) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ R : M.oneResponse T s t j c δ C κ, R.LeadingC1 :=
  complex_response_c1 T hst (fun _ : Unit => M.n j.1) (fun _ => unit j.2)
    (fun _ _ => M.A j) (fun _ => M.pos j.1) (fun _ => (M.smooth j).comp contDiff_snd)
    (fun _ _ _ hx => M.tangent j hx) c hc

theorem one_responses (hst : s < t) (c : ι × Bool → FourierSum 3 J)
    (hc : ∀ j l τ, ∀ x ∈ frontier D.carrier, ⟪D.normal x,(c j).F l τ x⟫ = 0) :
    ∃ C k : ι × Bool → ℝ, (∀ j, 0 < C j) ∧ (∀ j, 0 < k j) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ R : ∀ j, M.oneResponse T s t j (c j) δ (C j) (k j), ∀ j, (R j).LeadingC1 := by
  choose C k hC hk h using fun j => M.one_response T hst j (c j) (hc j)
  refine ⟨C,k,hC,hk,fun δ hδ h1 => ?_⟩
  choose R hR using fun j => h j δ hδ h1
  exact ⟨R,hR⟩

theorem correction_error (j : ι × Bool) (R : M.oneResponse T s t j c δ C κ)
    (hR : R.LeadingC1) (ht : τ ∈ Icc s t) {x : Point 3} (hx : x ∈ D.carrier) :
    ‖R.R τ x - δ • M.correction T j (τ/δ^2) x‖ ≤ C * δ^2 ∧
    ‖fderiv ℝ (fun y => R.R τ y - δ • M.correction T j (τ/δ^2) y) x‖ ≤ C * δ^2 := by
  constructor
  · simpa [correction] using R.leading τ ht x hx
  · simpa [correction] using hR τ ht x hx

end Exterior

end NavierStokes.Three
