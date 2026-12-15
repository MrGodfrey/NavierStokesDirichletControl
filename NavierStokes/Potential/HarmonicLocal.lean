module

public import NavierStokes.Potential.HarmonicShift
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Local vanishing implies global vanishing for distributions

A compact induction removes parts of the support successively. Each
removal is multiplication by one minus a smooth cutoff on a null patch.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Metric
open scoped Distributions

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} {U : Opens (Point d)} (T : 𝓓'(U, ℝ))

def nullRegion : Set (Point d) :=
  {x | ∃ B ∈ 𝓝 x, ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ B → T φ = 0}

theorem nullRegion_open : IsOpen (nullRegion T) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨B,hB,h⟩
  exact mem_of_superset (eventually_eventually_nhds.mpr hB) (fun _ hx => ⟨B,hx,h⟩)

theorem nullRegion_closedBall {x : Point d} (hx : x ∈ nullRegion T) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ closedBall x r → T φ = 0 := by
  obtain ⟨B,hB,h⟩ := hx
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hB
  exact ⟨r,hr, fun φ hφ => h φ (hφ.trans hs)⟩

private theorem remove_null_ball {x : Point d} {r : ℝ} (hr : 0 < r)
    (hs : ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ closedBall x r → T φ = 0)
    (φ : 𝓓(U, ℝ)) :
    ∃ ψ : 𝓓(U, ℝ), T ψ = T φ ∧ tsupport ψ ⊆ tsupport φ \ ball x (r/2) := by
  let χ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let θ : 𝓓(U, ℝ) := ⟨⇑φ * ⇑χ, φ.contDiff.mul χ.contDiff, φ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans φ.tsupport_subset⟩
  have hθ : T θ = 0 := hs _ (tsupport_mul_subset_right.trans χ.tsupport_eq.le)
  refine ⟨φ - θ, by rw [map_sub, hθ, sub_zero], ?_⟩
  intro y hy
  refine ⟨(tsupport_sub φ θ hy).elim id (fun h => tsupport_mul_subset_left h), ?_⟩
  intro hball
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
  filter_upwards [χ.eventuallyEq_one_of_mem_ball hball] with z hz
  change φ z - φ z * χ z = 0
  rw [show χ z = 1 from hz, mul_one, sub_self]

theorem eq_zero_of_nullRegion (h : (U : Set (Point d)) ⊆ nullRegion T) : T = 0 := by
  let P := fun s : Set (Point d) => ∀ φ : 𝓓(U, ℝ),
    ∃ ψ : 𝓓(U, ℝ), T ψ = T φ ∧ tsupport ψ ⊆ tsupport φ \ s
  have hp (φ : 𝓓(U, ℝ)) : P (tsupport φ) := by
    refine φ.hasCompactSupport.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact fun ψ => ⟨ψ,rfl,by simp⟩
    · intro s t hst ht ψ
      obtain ⟨z,hz,hs⟩ := ht ψ
      exact ⟨z,hz,hs.trans (sdiff_subset_sdiff_right hst)⟩
    · intro s t hs ht ψ
      obtain ⟨z,hz,hzs⟩ := hs ψ
      obtain ⟨w,hw,hwt⟩ := ht z
      refine ⟨w, hw.trans hz, ?_⟩
      intro y hy
      obtain ⟨hyz,hyt⟩ := hwt hy
      obtain ⟨hyψ,hys⟩ := hzs hyz
      exact ⟨hyψ,fun hy' => hy'.elim hys hyt⟩
    · intro x hx
      obtain ⟨r,hr,hs⟩ := nullRegion_closedBall T (h (φ.tsupport_subset hx))
      exact ⟨ball x (r/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),
        remove_null_ball T hr hs⟩
  ext φ
  obtain ⟨ψ,he,hs⟩ := hp φ φ
  have hz : ψ = 0 := by
    ext x
    exact image_eq_zero_of_notMem_tsupport (fun hx => (hs hx).2 (hs hx).1)
  rw [← he, hz, map_zero]
  rfl

end NavierStokes.Potential
