module

public import NavierStokes.Potential.HarmonicPairing
public import NavierStokes.Potential.HarmonicLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unique continuation for harmonic distributions

At a limit point x of the open zero region choose a closed ball in the
domain. A sufficiently short translation from a nearby zero point y to x
preserves the vanishing of each pairing by the harmonic family estimate.
The allowed translation distance depends on the outer ball alone. The
test radius may therefore be decreased after choosing y.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Metric
open scoped Distributions

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} [NeZero d] {U : Opens (Point d)} (T : 𝓓'(U, ℝ))

theorem nullRegion_propagate
    (hΔ : ∀ φ : 𝓓(U, ℝ), T (∑ i : Fin d, partialTest (axis i) (partialTest (axis i) φ)) = 0)
    {x y : Point d} {R : ℝ} (hR : 0 < R) (hU : closedBall x (4 * R) ⊆ (U : Set (Point d)))
    (hy : y ∈ nullRegion T) (hxy : dist x y < harmonicRadius d R) :
    x ∈ nullRegion T := by
  obtain ⟨s,hs,hy'⟩ := nullRegion_closedBall T hy
  let r := min R s
  have hr : 0 < r := lt_min hR hs
  let K : Compacts (Point d) := ⟨closedBall x (4 * R), isCompact_closedBall _ _⟩
  have hK : (K : Set (Point d)) ⊆ U := hU
  have hk : closedBall x (r + 3 * R) ⊆ (K : Set (Point d)) :=
    closedBall_subset_closedBall (by have hr' : r ≤ R := min_le_left _ _; linarith)
  rw [dist_eq_norm] at hxy
  refine ⟨closedBall x r, closedBall_mem_nhds _ hr, ?_⟩
  intro φ hφ
  let j : SmallTest U x r := ⟨φ,hφ⟩
  have hzero (k : SmallTest U x r) : T (translated hK k.val (x - y)) = 0 := by
    have hv : ‖x - y‖ < 3 * R := lt_trans (lt_min_iff.mp hxy).1 (by linarith)
    refine hy' _ ((translated_support hK (SmallTest.fits hk k hv)).trans ?_)
    intro z hz
    have h₁ : dist (z + (x - y)) x ≤ r := mem_closedBall.mp (k.property hz)
    have he : dist (z + (x - y)) x = dist z y := by
      rw [dist_eq_norm, dist_eq_norm, show z + (x - y) - x = z - y by abel]
    rw [he] at h₁
    exact mem_closedBall.mpr (h₁.trans (min_le_right _ _))
  have he : T (translated hK φ 0) = 0 :=
    (translated_harmonic hK T hk hΔ).zero_at_center j (x - y) hR hxy (fun _ => hzero _)
  rwa [translated_zero hK (SmallTest.fits hk j (by simp; positivity))] at he

/-- A scalar distribution annihilating Laplacians and vanishing on a
nonempty open subset of a connected open set vanishes identically. -/
theorem harmonicContinuation (U : Opens (Point d)) (hU : IsConnected (U : Set (Point d)))
    (T : 𝓓'(U, ℝ))
    (hΔ : ∀ φ : 𝓓(U, ℝ), T (∑ i : Fin d, TestFunction.lineDerivCLM ℝ (axis i)
      (TestFunction.lineDerivCLM ℝ (axis i) φ : 𝓓(U, ℝ))) = 0)
    (hB : ∃ B : Set (Point d), IsOpen B ∧ B.Nonempty ∧ B ⊆ U ∧
      ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ B → T φ = 0) :
    T = 0 := by
  obtain ⟨B,ho,⟨b,hb⟩,hsub,hz⟩ := hB
  refine eq_zero_of_nullRegion T (hU.isPreconnected.subset_left_of_subset_union
    (nullRegion_open T) (isClosed_closure (s := nullRegion T)).isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) ?_
    ⟨b,hsub hb,B,ho.mem_nhds hb,hz⟩)
  intro x hx
  by_cases hc : x ∈ closure (nullRegion T)
  · obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx)
    have hp : 0 < r/4 := by positivity
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hc _ (harmonicRadius_pos (d := d) hp)
    exact Or.inl (nullRegion_propagate T hΔ hp
      (by rwa [show 4 * (r / 4) = r by linarith]) hy hxy)
  · exact Or.inr hc

end NavierStokes.Potential
