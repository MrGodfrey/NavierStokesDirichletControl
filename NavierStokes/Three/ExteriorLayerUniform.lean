module

public import NavierStokes.Three.ExteriorLayer
public import NavierStokes.Three.WallOuter
import Mathlib.Tactic.Positivity

/-! # Constants independent of the frequency scale and the slow amplitudes -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Three

open Domain Stress Layers

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type} [Fintype J]

theorem fourier_eval_bound (D : Domain 3) (s t : ℝ) (c : FourierSum 3 J) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ τ ∈ Icc s t, ∀ θ, ∀ x ∈ closure D.carrier, ‖c.eval τ θ x‖ ≤ H := by
  choose C hC hc using fun j => c.bounded j
  choose K hk using fun j => (isCompact_Icc (a := s) (b := t) |>.prod D.compact_closure
    ).exists_bound_of_continuousOn (c.smooth j).continuous.continuousOn
  refine ⟨∑ j, C j * |K j|,Finset.sum_nonneg (fun j _ => mul_nonneg (hC j) (abs_nonneg _)),?_⟩
  intro τ ht θ x hx
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul]
  exact mul_le_mul ((le_add_of_nonneg_right (norm_nonneg _)).trans (hc j θ))
    ((hk j (τ,x) ⟨ht,hx⟩).trans (le_abs_self _)) (norm_nonneg _) (hC j)

variable [Fintype ι]

theorem Exterior.uniform_approx (M : Exterior D Q ι) (T : D.TubeWidth) (s t : ℝ)
    (c : ι × Bool → FourierSum 3 J) {C k : ι × Bool → ℝ}
    (hC : ∀ j, 0 ≤ C j) (hk : ∀ j, 0 < k j) :
    ∃ L κ : ℝ, 0 ≤ L ∧ 0 < κ ∧ ∀ {δ B : ℝ}
    (R : ∀ j, M.oneResponse T s t j (c j) δ (C j) (k j)) (α : ι → Smooth ℝ),
    0 ≤ δ → 0 ≤ B → (∀ i τ, ‖(α i).val τ‖ ≤ B) →
    ∃ V : ℝ → Point 3 → Point 3, ContDiff ℝ ∞ V.uncurry ∧
      (∀ τ, (∀ i, (α i).val τ = 0) → V τ = 0) ∧
      ∀ τ ∈ Icc s t, LayerSize T κ δ (L*B) (V τ) ∧
      ∀ x ∈ D.carrier,
        ‖(∑ j : ι × Bool, (α j.1).val τ • M.oneField T j (R j) τ x) -
          (M.outer T α δ τ x + V τ x)‖ ≤ L*B*δ^2 := by
  choose H hH he using fun j => fourier_eval_bound D s t (c j)
  have hpos : ∀ᶠ κ : ℝ in 𝓝[>] (0:ℝ), 0 < κ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ κ : ℝ in 𝓝[>] (0:ℝ), ∀ j, κ ≤ k j :=
    eventually_all.mpr fun j => ((eventually_lt_nhds (hk j)).filter_mono
      nhdsWithin_le_nhds).mono fun _ hz => hz.le
  obtain ⟨κ,hκ,hk'⟩ := (hpos.and hsmall).exists
  refine ⟨∑ j, (C j + H j),κ,Finset.sum_nonneg (fun j _ => add_nonneg (hC j) (hH j)),hκ,?_⟩
  intro δ B R α hδ hB ha
  obtain ⟨V,hV,hz,h⟩ := M.layer_approx T c R α hδ hC hk' hB ha
    (H := H) fun j τ ht x hx => he j τ ht _ x (subset_closure hx)
  refine ⟨V,hV,hz,fun τ ht => ⟨(h τ ht).1.mono hδ ?_,(h τ ht).2⟩⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (hH j)) hB

end NavierStokes.Three
