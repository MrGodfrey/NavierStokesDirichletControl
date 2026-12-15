module

public import NavierStokes.Harmonic.Resolvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Frequency-uniform velocity and form estimates

A decomposition of the input into a small ambient error and a bounded
form functional suffices. The sine coordinate obeys the same work bound. -/

@[expose] public section

open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Harmonic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {ω M : ℝ} {P : ℝ → H →L[ℝ] H}


variable {u : H} {K : ℝ}

def Work (i : V →L[ℝ] H) (δ K : ℝ) (u : H) : Prop :=
  ∀ q : H, ⟪q,u⟫ ≤ K * (‖q‖ + δ⁻¹ * ‖i.adjoint q‖)

theorem work_of_norm (hδ : 0 < δ) (hu : ‖u‖ ≤ K) : Work i δ K u := by
  intro q
  exact (real_inner_le_norm q u).trans (by
    rw [mul_comm ‖q‖]
    exact mul_le_mul hu (le_add_of_nonneg_right (by positivity))
      (norm_nonneg _) ((norm_nonneg _).trans hu))

private theorem scalar {q z v w : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (hω : 1 ≤ δ^2 * ω)
    (he : q^2+z^2+ω*(v^2+w^2) ≤ K*(q+δ⁻¹*v) + K*(z+δ⁻¹*w)) :
    q ≤ 2*K ∧ z ≤ 2*K ∧ δ⁻¹*v ≤ 2*K ∧ δ⁻¹*w ≤ 2*K := by
  have h : δ⁻¹^2 ≤ ω := by
    rw [inv_pow,inv_le_iff_one_le_mul₀' (by positivity)]
    exact hω
  have hm := mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg v) (sq_nonneg w))
  have ht : q^2+z^2+(δ⁻¹*v)^2+(δ⁻¹*w)^2 ≤ (2*K)^2 := by
    linarith only [he,hm,sq_nonneg (K-q),sq_nonneg (K-z),
      sq_nonneg (K-δ⁻¹*v),sq_nonneg (K-δ⁻¹*w)]
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ (by positivity) <;>
    linarith only [ht,sq_nonneg q,sq_nonneg z,sq_nonneg (δ⁻¹*v),sq_nonneg (δ⁻¹*w)]

omit [CompleteSpace V] in
private theorem form_norm {v : V} (hδ : 0 < δ) (hω : 1 ≤ δ^2 * ω) (hl : δ^2 * ω ≤ 4)
    (hv : δ⁻¹*‖v‖ ≤ 2*K) : δ * ‖ω • v‖ ≤ 8*K := by
  have h : 0 < ω := pos_of_mul_pos_right (zero_lt_one.trans_le hω) (sq_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h]
  calc
    _ = δ^2 * ω * (δ⁻¹*‖v‖) := by field_simp
    _ ≤ 4 * (2*K) := mul_le_mul hl hv (by positivity) (by norm_num)
    _ = _ := by ring

theorem Work.bounds (hu : Work i δ K u) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hω : 1 ≤ δ^2 * ω) (hl : δ^2 * ω ≤ 4) :
    ‖cosine i ω u‖ ≤ 2*K ∧ ‖sine i ω u‖ ≤ 2*K ∧
    δ * ‖cosineV i ω u‖ ≤ 8*K ∧ δ * ‖sineV i ω u‖ ≤ 8*K := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := scalar hK hδ hω
    ((energy i ω u).le.trans (add_le_add (hu _) (hu _)))
  exact ⟨h₁,h₂,form_norm hδ hω hl h₄,form_norm hδ hω hl h₃⟩

end NavierStokes.Harmonic
