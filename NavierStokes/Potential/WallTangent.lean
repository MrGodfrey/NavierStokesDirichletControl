module

public import NavierStokes.Potential.WallLocal

/-!
# Realizing arbitrary smooth fields tangent to the boundary

A finite smooth partition separates the interior and wall contributions.
Every local motion uses the same parameter direction. Composition thus
adds the initial velocities and realizes the field on the entire closure.
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {X : Point d → Point d}

namespace WallJet

def patch : Option D.WallBox → Set (Point d)
  | none => D.carrier
  | some B => B.patch

theorem patch_open : ∀ i, IsOpen (patch D i)
  | none => D.isOpen
  | some B => B.isOpen_patch

theorem patch_cover : closure D.carrier ⊆ ⋃ i, patch D i := by
  intro x hx
  by_cases hi : x ∈ D.carrier
  · exact mem_iUnion.mpr ⟨none, hi⟩
  have hw : x ∈ frontier D.carrier := by
    rw [D.isOpen.frontier_eq]
    exact ⟨hx, hi⟩
  obtain ⟨B, rfl⟩ := wallBox_exists hw
  exact mem_iUnion.mpr ⟨some B, B.center_mem⟩

theorem localized {v : Point d} {L : Point d →L[ℝ] ℝ} (hv : L v = 1)
    (hs : ContDiff ℝ ∞ X) (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y, X y⟫ = 0)
    {i : Option D.WallBox} {K : Set (Point d)} (hk : IsCompact K)
    (hsub : K ⊆ patch D i) (hoff : ∀ y ∉ K, X y = 0) : D.WallJet v X := by
  cases i with
  | none =>
    obtain ⟨x,hx⟩ := D.connected.nonempty
    refine (interiorWallChart hx).local_jet hv hs hk hsub hoff ?_
    exact Eventually.of_forall fun _ y hy _ hz _ => ⟨fun _ => hsub hy, fun _ => hz⟩
  | some B =>
    refine (B.chart.toWallChart B.onWall).local_jet hv hs hk (fun _ hy => (hsub hy).1) hoff ?_
    exact (B.eventually_side hs ht).mono fun _ h y hy => h y (hsub hy)

end WallJet

theorem exists_motion_on_closure {v : Point d} {L : Point d →L[ℝ] ℝ} (hv : L v = 1)
    (hs : ContDiff ℝ ∞ X) (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y, X y⟫ = 0) :
    ∃ M : D.WallMotion, ∀ y ∈ closure D.carrier, fderiv ℝ (fun p => M.phi p y) 0 v = X y := by
  obtain ⟨s,χ,V,_,hV,hχ,hsum⟩ := finite_smooth_partition (WallJet.patch D)
    (WallJet.patch_open D) D.compact_closure (WallJet.patch_cover D)
  let Y := fun i y => χ i y • X y
  have hj (i : Option D.WallBox) : D.WallJet v (Y i) := by
    obtain ⟨hi, hK, hsub, _⟩ := hχ i
    refine WallJet.localized D hv (hi.smul hs) ?_ hK hsub ?_
    · intro y hy
      rw [real_inner_smul_right, ht y hy, mul_zero]
    · intro y hy
      have hzero : χ i y = 0 := by
        by_contra h
        exact hy (subset_closure (show y ∈ Function.support (χ i) from h))
      simp only [Y, hzero, zero_smul]
  obtain ⟨M,hM⟩ := (WallJet.sum s hj).motion
  refine ⟨M, fun y hy => (hM y).trans ?_⟩
  rw [Finset.sum_apply]
  change (∑ i ∈ s, χ i y • X y) = X y
  rw [← Finset.sum_smul, hsum y (hV hy), one_smul]

/-- The parameter direction can always be chosen to be the first axis. -/
theorem exists_motion [NeZero d] (hs : ContDiff ℝ ∞ X)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x, X x⟫ = 0) :
    ∃ (M : D.WallMotion) (v : Point d),
      ∀ x ∈ D.carrier, fderiv ℝ (fun p => M.phi p x) 0 v = X x := by
  let i : Fin d := 0
  have hv : (EuclideanSpace.proj (𝕜 := ℝ) i) (axis i) = 1 := by simp [axis]
  obtain ⟨M,hM⟩ := D.exists_motion_on_closure hv hs ht
  exact ⟨M, axis i, fun x hx => hM x (subset_closure hx)⟩

end NavierStokes.Domain
