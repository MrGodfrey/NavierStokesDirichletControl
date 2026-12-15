module

public import NavierStokes.Stress.SmoothFrame
public import NavierStokes.Stress.Remainder

/-!
# Support and all-order bounds for compact waves

The seminorms used in the abstract estimate are operator norms of full
spacetime derivatives at an arbitrary point, component and order. The
two frequency-independent coefficient fields have compact support, so
their bounds can be taken uniform over these choices through order k.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open scoped ContDiff
open Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
variable {K : Set E}

namespace Smooth

theorem Supported.D {f : Smooth E} (hf : Supported K f) (u : E) :
    Supported K (D u f) := (tsupport_D _ _).trans hf

omit [Fintype I] in
theorem Supported.d {f : Smooth E} (hf : Supported K f) (a : Axes E I) (i : I) :
    Supported K (a.d i f) := hf.D _

omit [DecidableEq I] in
theorem uniform_bounds (hK : IsCompact K) {f : I → Smooth E} (hf : ∀ i, Supported K (f i))
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ n ≤ k, ∀ x,
    ‖iteratedFDeriv ℝ n (f i).val x‖ ≤ C := by
  have key (i : I) := ((hf i).compact hK).exists_bound_iteratedFDeriv (regular (f i)) k
  choose C pos bound using key
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => pos i), fun i n hn x => ?_⟩
  exact (bound i n hn x).trans
    (Finset.single_le_sum (f := C) (fun j _ => pos j) (Finset.mem_univ i))

omit [DecidableEq I] in
theorem remainder_estimate (d : I → Smooth E →ₗ[ℝ] Smooth E)
    (B C : I → I → Smooth E) (hK : IsCompact K)
    (hB : ∀ i, Supported K (halfDiv d B i)) (hC : ∀ i, Supported K (halfDiv d C i))
    (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℝ, 1 ≤ N → ∀ i, ∀ n ≤ k, ∀ x,
      ‖iteratedFDeriv ℝ n (halfDiv d (fun i j =>
        const N⁻¹ ^ 2 * B i j + const N⁻¹ ^ 4 * C i j) i).val x‖ ≤ (N⁻¹) ^ 2 * A := by
  obtain ⟨U, hu, bu⟩ := uniform_bounds hK hB k
  obtain ⟨V, hv, bv⟩ := uniform_bounds hK hC k
  refine ⟨U + V, add_nonneg hu hv, fun N hn i n hnk x => ?_⟩
  let p : (I → Smooth E) → ℝ := fun f => ‖iteratedFDeriv ℝ n (f i).val x‖
  have smooth (f : I → Smooth E) : ContDiffAt ℝ n (f i).val x :=
    ((regular (f i)).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt
  have tri (f g) : p (f + g) ≤ p f + p g := by
    change ‖iteratedFDeriv ℝ n ((f i).val + (g i).val) x‖ ≤ _
    rw [iteratedFDeriv_add_apply (smooth f) (smooth g)]
    exact norm_add_le _ _
  have hom (r : ℝ) (hr : 0 ≤ r) (f) : p (r • f) = r * p f := by
    change ‖iteratedFDeriv ℝ n (r • (f i).val) x‖ = _
    rw [iteratedFDeriv_const_smul_apply (smooth f), norm_smul, Real.norm_of_nonneg hr]
  exact (remainder_bound d B C p (fun _ => norm_nonneg _) tri hom N hn (const N⁻¹)
    (const_mul _)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (bu i n hnk x) (bv i n hnk x)) (sq_nonneg _))

end Smooth

namespace Axes

variable (a : Axes E I) (v : I)

theorem supported_potential (hK : IsClosed K) {ψ : Smooth E} (hψ : Supported K ψ)
    (i : I) : Supported K (potential a.d v ψ i) := by
  apply supported_of_off hK
  intro x hx
  have hz (j k : I) := ((hψ.d a k).d a j).off x hx
  simp [potential, map_neg, apply_ite (ev x), hz]

theorem supported_transport (hK : IsClosed K) {α : Smooth E} (hα : Supported K α)
    (ξ : I → Smooth E) (i : I) : Supported K (transport a.d v ξ α i) := by
  apply supported_of_off hK
  intro x hx
  have hz (j : I) := (hα.d a j).off x hx
  simp [transport, apply_ite (ev x), hz]

theorem supported_halfDiv (hK : IsClosed K) {B : I → I → Smooth E}
    (hB : ∀ i j, Supported K (B i j)) (i : I) :
    Supported K (halfDiv a.d B i) := by
  apply supported_of_off hK
  intro x hx
  simp [halfDiv, fun j => ((hB i j).d a j).off x hx]

theorem supported_second (hK : IsClosed K) {α : L → Smooth E}
    (hα : ∀ l, Supported K (α l)) (ξ : L → I → Smooth E) (i j : I) :
    Supported K (secondOrder a.d v α ξ i j) := by
  apply supported_of_off hK
  intro x hx
  have hz (l) := (hα l).off x hx
  have htr (l) := (a.supported_transport v hK (hα l) (ξ l) i).off x hx
  simp [secondOrder, hz, htr]

theorem supported_fourth (hK : IsClosed K) {α : L → Smooth E}
    (hα : ∀ l, Supported K (α l)) (i j : I) :
    Supported K (fourthOrder a.d v α i j) := by
  apply supported_of_off hK
  intro x hx
  simp [fourthOrder, fun l => (a.supported_potential v hK (hα l) i).off x hx]

end Axes

end
end NavierStokes.Stress
