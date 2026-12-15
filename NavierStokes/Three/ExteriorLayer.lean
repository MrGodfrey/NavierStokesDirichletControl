module

public import NavierStokes.Three.ExteriorLayerPhase
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximating the exterior field by a finite family of physical layers -/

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

abbrev oneResponse (s t : ℝ) (j : ι × Bool) (c : FourierSum 3 J) (δ C κ : ℝ) :=
  ComplexResponse T s t (fun _ : Unit => M.n j.1) (fun _ => unit j.2)
    (fun _ _ => M.A j) c δ C κ

def oneField (j : ι × Bool) (R : M.oneResponse T s t j c δ C κ) (τ : ℝ) (x : Point 3) :=
  complexSum (fun _ : Unit => M.n j.1) (fun _ => unit j.2) (fun _ _ => M.A j) τ (τ/δ^2) x +
    R.R τ x + δ^2 • c.eval τ (τ/δ^2) x + R.L τ x

theorem oneField_wall (j : ι × Bool) (R : M.oneResponse T s t j c δ C κ) (ht : τ ∈ Icc s t)
    {x : Point 3} (hx : x ∈ frontier D.carrier) : M.oneField T j R τ x = 0 := R.wall τ ht x hx

theorem one_error (j : ι × Bool) (R : M.oneResponse T s t j c δ C κ)
    (ht : τ ∈ Icc s t) {x : Point 3} (hx : x ∈ D.carrier)
    {H : ℝ} (hc : ‖c.eval τ (τ/δ^2) x‖ ≤ H) :
    ‖M.oneField T j R τ x -
      (wave (M.n j.1) (unit j.2) (τ/δ^2) • M.A j x +
        δ • M.correction T j (τ/δ^2) x + R.L τ x)‖ ≤ (C+H) * δ^2 := by
  have h : ‖R.R τ x - δ • M.correction T j (τ/δ^2) x‖ ≤ C*δ^2 := by
    simpa [correction] using R.leading τ ht x hx
  have he : ‖δ^2 • c.eval τ (τ/δ^2) x‖ ≤ H*δ^2 := by
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  rw [add_mul]
  refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add_le _ _).trans (add_le_add h he))
  simp [oneField,complexSum]
  abel

variable [Fintype ι]

def combinedLayer (c : ι × Bool → FourierSum 3 J) {C k : ι × Bool → ℝ}
    (R : ∀ j, M.oneResponse T s t j (c j) δ (C j) (k j))
    (α : ι → Smooth ℝ) (τ : ℝ) (x : Point 3) :=
  ∑ j : ι × Bool, (α j.1).val τ • (R j).L τ x

theorem layer_approx (c : ι × Bool → FourierSum 3 J) {C k H : ι × Bool → ℝ}
    (R : ∀ j, M.oneResponse T s t j (c j) δ (C j) (k j)) (α : ι → Smooth ℝ)
    (hδ : 0 ≤ δ) (hC : ∀ j, 0 ≤ C j) (hk : ∀ j, κ ≤ k j)
    (hB : 0 ≤ B) (ha : ∀ i τ, ‖(α i).val τ‖ ≤ B)
    (hc : ∀ j τ, τ ∈ Icc s t → ∀ x ∈ D.carrier, ‖(c j).eval τ (τ/δ^2) x‖ ≤ H j) :
    ∃ V : ℝ → Point 3 → Point 3, ContDiff ℝ ∞ V.uncurry ∧
      (∀ τ, (∀ i, (α i).val τ = 0) → V τ = 0) ∧
      ∀ τ ∈ Icc s t, LayerSize T κ δ ((∑ j, C j)*B) (V τ) ∧
      ∀ x ∈ D.carrier,
        ‖(∑ j : ι × Bool, (α j.1).val τ • M.oneField T j (R j) τ x) -
          (M.outer T α δ τ x + V τ x)‖ ≤ (∑ j, (C j + H j))*B*δ^2 := by
  refine ⟨M.combinedLayer T c R α,?_,?_,?_⟩
  · unfold combinedLayer Function.uncurry
    exact ContDiff.sum fun j _ =>
      ((α j.1).regular.comp contDiff_fst).smul (R j).layer
  · intro τ hz
    funext x
    simp [combinedLayer,hz]
  intro τ ht
  refine ⟨LayerSize.combine (r := fun j : ι × Bool => (α j.1).val τ)
    (fun j => LayerSize.response (R j) ht hδ) hδ hC hk (fun j => ha j.1 τ),?_⟩
  intro x hx
  rw [← M.correction_sum T α δ τ hx,combinedLayer,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← smul_add,← smul_sub,norm_smul]
  exact (mul_le_mul (ha j.1 τ) (M.one_error T j (R j) ht hx (hc j τ ht x hx))
    (norm_nonneg _) hB).trans_eq (by ring)

end Exterior

end NavierStokes.Three
