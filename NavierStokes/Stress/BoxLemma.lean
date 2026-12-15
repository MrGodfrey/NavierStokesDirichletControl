module

public import NavierStokes.Stress.BoxVertical

/-!
# Compactly supported quadratic terms, lem:compactstress

We use ambient smooth functions whose topological supports are compact
subsets of the given open cylinder. The rigid-motion tests are integrals
over G. The finite real waves are constructed simultaneously for all N.
Their scalar inputs and normalized potentials satisfy eq:vertpot on G.
-/

@[expose] public section

namespace NavierStokes.Stress.BoxVolume

noncomputable section

open Smooth Set

variable {I : Set ℝ}

/-- The same family satisfies eq:stressvert, including the all-order estimate,
and the normalized Poisson problem for every real mode. -/
structure NormalizedFamily {d : ℕ} {J : Type*} [Fintype J]
    (G : Set (Space d)) (K : Set (SpaceTime d)) (v : Fin d)
    (g : Fin d → Smooth (SpaceTime d)) (w : StressFamily (SpaceTime d) (Fin d) J) : Prop
    extends StressFamily.Valid w (spatialAxes d) v K g where
  vertical : ∀ N l, Vertical G K v (w.P N l) (-(spatialAxes d).d v (w.ψ N l))
    (∑ j, (spatialAxes d).d j ((spatialAxes d).d j (w.ψ N l)))

/-- Lemma compactstress, with the original horizontal rigid-motion tests. -/
theorem compactstress {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    (hI : IsOpen I) {G : Set (Space 3)} (hQ : region a b ⊆ G)
    (g : Fin 3 → Smooth (SpaceTime 3)) (hc : ∀ i, HasCompactSupport (g i).val)
    (hg : ∀ i, Supported (I ×ˢ region a b) (g i)) (hm : ZeroMoments I G g) :
    ∃ (K : Set (SpaceTime 3)) (w : StressFamily (SpaceTime 3) (Fin 3) (WaveIndex (Fin 9))),
      IsCompact K ∧ K ⊆ I ×ˢ region a b ∧ (∀ i, Supported K (g i)) ∧
      NormalizedFamily G K 2 g w := by
  obtain ⟨K, hK, hs, hgK, w, hw⟩ := compactStress_three hab hI hQ g hc hg hm
  refine ⟨K, w, hK, hs, hgK, hw, ?_⟩
  exact vertical_mode 2 hQ hK hs
    (integral_derivative 2 [2,1,0] (by decide) (fun u {_} h => raw_three u h) hab hQ hK hs) hw

/-- Planar counterpart with second coordinate as vertical direction. -/
theorem compactstress_planar {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (hI : IsOpen I) {G : Set (Space 2)} (hQ : region a b ⊆ G)
    (g : Fin 2 → Smooth (SpaceTime 2)) (hc : ∀ i, HasCompactSupport (g i).val)
    (hg : ∀ i, Supported (I ×ˢ region a b) (g i))
    (hm : ∀ t ∈ I, (∫ y in G, ev (t,y) (g 0)) = 0) :
    ∃ (K : Set (SpaceTime 2)) (w : StressFamily (SpaceTime 2) (Fin 2) (WaveIndex (Fin 3))),
      IsCompact K ∧ K ⊆ I ×ˢ region a b ∧ (∀ i, Supported K (g i)) ∧
      NormalizedFamily G K 1 g w := by
  obtain ⟨K, hK, hs, hgK, w, hw⟩ := compactStress_two hab hI hQ g hc hg hm
  refine ⟨K, w, hK, hs, hgK, hw, ?_⟩
  exact vertical_mode 1 hQ hK hs
    (integral_derivative 1 [1,0] (by decide) (fun u {_} h => raw_two u h) hab hQ hK hs) hw

end
end NavierStokes.Stress.BoxVolume
