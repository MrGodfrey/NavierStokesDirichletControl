module

public import NavierStokes.Iteration.Steps
public import NavierStokes.Iteration.Traces

/-!
# The final trace in the sum of weak formulations

The norm of the pairing with a fixed test field is controlled by a fixed
multiple of the radius. This suffices both for convergence along the
ordered partial sums and for absolute summability of the signed integrals.
-/

@[expose] public section

open Filter
open scoped Topology

namespace NavierStokes.Iteration

variable {E : Type*} [NormedAddCommGroup E]

/-- Cancellation in a countable family of weak identities, provided the
endpoint pairings are absolutely summable. -/
theorem hasSum_of_traces {trace bulk : ℕ → E}
    (step : ∀ j, bulk j + trace (j+1) = trace j) (ht : Summable trace) :
    HasSum bulk (trace 0) := by
  have hb : Summable bulk :=
    (ht.sub ((summable_nat_add_iff 1).mpr ht)).congr fun j => (eq_sub_iff_add_eq.mpr (step j)).symm
  have eq (n : ℕ) : ∑ j ∈ Finset.range n, bulk j = trace 0 - trace n := by
    have hr : (List.range n).toFinset = Finset.range n := by ext; simp
    rw [← hr, List.sum_toFinset _ List.nodup_range, eq_sub_iff_add_eq]
    exact cancel_traces step n
  rw [hb.hasSum_iff_tendsto_nat]
  simp_rw [eq]
  simpa using (tendsto_const_nhds (x := trace 0) (f := atTop)).sub ht.tendsto_atTop_zero

/-- The schedule's radius bound discharges the preceding summability condition. -/
theorem Schedule.hasSum_of_bound [CompleteSpace E] {L : ℝ} {p C : ℕ → ℝ}
    (s : Schedule L p C) {trace bulk : ℕ → E} (step : ∀ j, bulk j + trace (j+1) = trace j)
    {A : ℝ} (hA : 0 ≤ A) (bound : ∀ j, ‖trace j‖ ≤ A * s.r j) :
    HasSum bulk (trace 0) := by
  apply hasSum_of_traces step
  exact Summable.of_norm_bounded (s.finite.mul_left A) fun j =>
    (bound j).trans (mul_le_mul_of_nonneg_left (s.radius_le j) hA)

end NavierStokes.Iteration
