module

public import NavierStokes.BoundaryLocal.InteriorOrder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform pointwise bounds for all derivatives on the closed spatial domain -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong Pressure

variable {d : ℕ} [NeZero d] (D : Domain d)

theorem interior_joint (l : ℕ) :
    ∃ N : ℕ, ∀ M : ℕ → ℕ → ℝ, (∀ k j, 0 ≤ M k j) → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {B : ℝ → HilbertMap D.VGraph D.Velocity} {a b δ R : ℝ}
        {w : ℝ → D.VGraph} {f : D.Path},
      LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion B (Ioo a b) w f →
      DriftJet D B (Ioo a b) M → (∀ k, SmoothOrder D k (D.massInclusion ∘ w) (Ioo a b)) →
      (∀ z ∈ Ioo a b, ‖w z‖ ≤ R ∧ JetBound (l+(l+d)+1) f z R ∧
        ∀ k ≤ l+d, SobolevJet D k (l+(l+d)) f (Ioo a b) z R) →
      0 < δ → δ ≤ 1 → ∀ t ∈ Ioo a b, a+δ ≤ t → ∀ x ∈ closure D.carrier,
      ‖iteratedFDerivWithin ℝ l (field (D.massInclusion ∘ w))
        (Ioo a b ×ˢ closure D.carrier) (t,x)‖ ≤ C * δ⁻¹^N * R := by
  obtain ⟨N,hN⟩ := interior_jet_bound D (l+d) l
  obtain ⟨A,_,ha⟩ := field_bound D
  refine ⟨N,fun M hM => ?_⟩
  obtain ⟨C,_,hc⟩ := hN M hM
  let hl : l+d ≤ l+d+2 := by omega
  let K := ((d:ℝ)+1)^l * A * ‖D.vectorSobolevLower hl‖ * ‖D.stokesVelocityLift (l+d)‖ * C
  refine ⟨max K 1,le_max_right _ _,?_⟩
  intro B a b δ R w f h hB hu hg hδ hd t ht hgap x hx
  have he := hc h hB hg hδ hd t ht hgap
  have hv := (he.velocity h ht).lower hl isOpen_Ioo ht
  have hr := (norm_nonneg _).trans (hg t ht).1
  refine (ha l hu isOpen_Ioo (p := (t,x)) ⟨ht,hx⟩ hv).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hr)
  unfold K
  exact le_of_eq (by ring)

theorem interior_field_bound (l : ℕ) :
    ∃ N : ℕ, ∀ M : ℕ → ℕ → ℝ, (∀ k j, 0 ≤ M k j) → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {B : ℝ → HilbertMap D.VGraph D.Velocity} {a b δ R : ℝ}
        {w : ℝ → D.VGraph} {F : SpaceTime d → Point d} (hF : ContDiff ℝ ∞ F),
      LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion B (Ioo a b) w
        (bodySlice D hF.continuous) →
      DriftJet D B (Ioo a b) M →
      (∀ z ∈ Ioo a b, ‖w z‖ ≤ R ∧
        ∀ x ∈ D.carrier, JetBound (3*l+2*d+1) F (z,x) R) →
      0 < δ → δ ≤ 1 → ∀ t ∈ Ioo a b, a+δ ≤ t → ∀ x ∈ closure D.carrier,
      ‖iteratedFDerivWithin ℝ l (field (D.massInclusion ∘ w))
        (Ioo a b ×ˢ closure D.carrier) (t,x)‖ ≤ C * δ⁻¹^N * R := by
  obtain ⟨N,hN⟩ := interior_joint D l
  refine ⟨N,fun M hM => ?_⟩
  obtain ⟨C,hC,hc⟩ := hN M hM
  let K := max 1 (max (‖D.vectorSobolevEmbed 0‖*‖D.scalarOne‖) ‖D.scalarOne‖)
  refine ⟨C*K,one_le_mul_of_one_le_of_one_le hC (le_max_left _ _),?_⟩
  intro B a b δ R w F hF h hB hg hδ hd t ht hgap x hx
  rw [show C*K*δ⁻¹^N*R = C*δ⁻¹^N*(K*R) by ring]
  refine hc h hB (h.body_orders (hF := hF) hB).1 ?_ hδ hd t ht hgap x hx
  intro z hz
  obtain ⟨hw,hf⟩ := hg z hz
  have hr := (norm_nonneg _).trans hw
  refine ⟨hw.trans (le_mul_of_one_le_left hr (le_max_left _ _)),?_,fun k hk => ?_⟩
  · refine (body_time_bound D hF hr (fun y hy => (hf y hy).lower (by omega))).mono ?_
    rw [mul_comm R,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hr
  · refine (body_force_bound D hF hr (fun y hy => (hf y hy).lower (by omega))).mono ?_
    rw [mul_comm R]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr

end NavierStokes.Linear
