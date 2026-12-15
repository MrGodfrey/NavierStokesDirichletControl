module

public import NavierStokes.Stress.BoxCompact

/-!
# Compact stress from the horizontal rigid-motion conditions

The force is a smooth field on the full spacetime with compact support
inside the given open cylinder. Its moments are tested only for times in
the cylinder and are integrated over the spatial domain G.
-/

@[expose] public section

namespace NavierStokes.Stress.BoxVolume

noncomputable section

open Smooth Set MeasureTheory

variable {d : ℕ} {I : Set ℝ} {S : Set ℝ}

/-- The action of every horizontal rigid motion (b₁-λx₂,b₂+λx₁,0). -/
def ZeroMoments (I : Set ℝ) (G : Set (Space 3)) (g : Fin 3 → Smooth (SpaceTime 3)) : Prop :=
  ∀ t ∈ I, ∀ b₁ b₂ r : ℝ, (∫ y in G, (b₁ - r * y 1) * ev (t,y) (g 0) +
    (b₂ + r * y 0) * ev (t,y) (g 1)) = 0

theorem ev_position (w : Fin d → BoxWindow) (hS : IsClosed S) (i : Fin d)
    (t : ℝ) (y : Space d) : ev (t,y) ((system w S hS).position i) = y i := rfl

theorem raw_three_zero (w : Fin 3 → BoxWindow) (hc : IsCompact S)
    {Q G : Set (Space 3)} (hQ : Q ⊆ G) (hs : (system w S hc.isClosed).K ⊆ I ×ˢ Q)
    {f : Smooth (SpaceTime 3)} (hf : Supported (system w S hc.isClosed).K f)
    (h : ∀ t ∈ I, (∫ y in G, ev (t,y) f) = 0) :
    (system w S hc.isClosed).raw [2,1,0] f = 0 := by
  apply Smooth.ext
  intro x
  rw [raw_three w hc hf, map_zero]
  exact extend_zero hQ (f := f) (Set.Subset.trans hf hs) h x.1

set_option maxHeartbeats 800000 in
theorem compactStress_three {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    (hI : IsOpen I) {G : Set (Space 3)} (hQ : region a b ⊆ G)
    (g : Fin 3 → Smooth (SpaceTime 3)) (hc : ∀ i, HasCompactSupport (g i).val)
    (hg : ∀ i, Supported (I ×ˢ region a b) (g i)) (hm : ZeroMoments I G g) :
    ∃ T : Set (SpaceTime 3), IsCompact T ∧ T ⊆ I ×ˢ region a b ∧
      (∀ i, Supported T (g i)) ∧ CompactStress (spatialAxes 3) 2 T g (WaveIndex (Fin 9)) := by
  obtain ⟨K, hK, hsub, hK'⟩ := common_support hc hg
  obtain ⟨w, S, hS, small, large⟩ := fit_support hab hK hsub
  let s := system w S hS.isClosed
  have hs (i) : Supported s.K (g i) := Set.Subset.trans (hK' i) small
  have m₀ := raw_three_zero w hS hQ large (hs 0)
    (fun t ht => by simpa using hm t ht 1 0 0)
  have m₁ := raw_three_zero w hS hQ large (hs 1)
    (fun t ht => by simpa using hm t ht 0 1 0)
  have hr : Supported s.K (s.position 0 * g 1 - s.position 1 * g 0) := by
    apply (supportedFields s.K).sub_mem
    · exact (tsupport_mul_subset_right (f := (s.position 0).val) (g := (g 1).val)).trans (hs 1)
    · exact (tsupport_mul_subset_right (f := (s.position 1).val) (g := (g 0).val)).trans (hs 0)
  have rot := raw_three_zero w hS hQ large hr (by
    intro t ht
    simpa [s, ev_position, sub_eq_add_neg, add_comm] using hm t ht 0 0 1)
  rw [map_sub, sub_eq_zero] at rot
  obtain ⟨T, hT, hsT, hTU, hbalance⟩ :=
    s.balance_three (compact_system w hS.isClosed hS) (hI.prod (open_region a b))
      large g hs m₀ m₁ rot
  exact ⟨T, hT, hTU, fun i => Set.Subset.trans (hs i) hsT, hbalance⟩

set_option maxHeartbeats 600000 in
theorem compactStress_two {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (hI : IsOpen I) {G : Set (Space 2)} (hQ : region a b ⊆ G)
    (g : Fin 2 → Smooth (SpaceTime 2)) (hc : ∀ i, HasCompactSupport (g i).val)
    (hg : ∀ i, Supported (I ×ˢ region a b) (g i))
    (hm : ∀ t ∈ I, (∫ y in G, ev (t,y) (g 0)) = 0) :
    ∃ T : Set (SpaceTime 2), IsCompact T ∧ T ⊆ I ×ˢ region a b ∧
      (∀ i, Supported T (g i)) ∧ CompactStress (spatialAxes 2) 1 T g (WaveIndex (Fin 3)) := by
  obtain ⟨K, hK, hsub, hK'⟩ := common_support hc hg
  obtain ⟨w, S, hS, small, large⟩ := fit_support hab hK hsub
  let s := system w S hS.isClosed
  have hs (i) : Supported s.K (g i) := Set.Subset.trans (hK' i) small
  have m₀ : s.raw [1,0] (g 0) = 0 := by
    apply Smooth.ext
    intro x
    rw [raw_two w hS (hs 0), map_zero]
    exact extend_zero hQ (hg 0) hm x.1
  obtain ⟨T, hT, hsT, hTU, hbalance⟩ :=
    s.balance_two (compact_system w hS.isClosed hS) (hI.prod (open_region a b)) large g hs m₀
  exact ⟨T, hT, hTU, fun i => Set.Subset.trans (hs i) hsT, hbalance⟩

end
end NavierStokes.Stress.BoxVolume
