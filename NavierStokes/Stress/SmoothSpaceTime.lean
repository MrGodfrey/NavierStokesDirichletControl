module

public import NavierStokes.Stress.SmoothCutoff
public import NavierStokes.Stress.SmoothWaveBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Compact waves with the Euclidean spatial directions

The derivative in direction i acts on the actual spacetime by the
vector (0,eᵢ). U can be any open cylinder inside the control region.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open Smooth

abbrev SpaceTime (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin d)

def spatialAxes (d : ℕ) : Axes (SpaceTime d) (Fin d) where
  vec i := (0, EuclideanSpace.single i 1)
  coord j := (EuclideanSpace.proj j).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  dual := by
    intro i j
    change EuclideanSpace.single i (1 : ℝ) j = _
    simp [PiLp.single_apply, eq_comm]

theorem spatialAxes_apply {d : ℕ} (i : Fin d) (f : Smooth (SpaceTime d)) (x : SpaceTime d) :
    ev x ((spatialAxes d).d i f) = fderiv ℝ f.val x (0, EuclideanSpace.single i 1) := rfl

theorem spatialAxes_time (d : ℕ) (j : Fin d) :
    (spatialAxes d).coord j (1, 0) = 0 := by
  change EuclideanSpace.proj j (0 : EuclideanSpace ℝ (Fin d)) = 0
  exact map_zero _

/-- In 2D the only prescribed row divergence is the first one. -/
theorem compactStress_two {K U : Set (SpaceTime 2)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (g : Fin 2 → Smooth (SpaceTime 2)) (hg : ∀ i, Supported K (g i))
    (M : Fin 2 → Fin 2 → Smooth (SpaceTime 2)) (hM : ∀ i j, Supported K (M i j))
    (hs : ∀ i j, M i j = M j i)
    (hor : (∑ j, (spatialAxes 2).d j (M 0 j)) = (-2 : ℝ) • g 0) :
    ∃ T : Set (SpaceTime 2), IsCompact T ∧ K ⊆ T ∧ T ⊆ U ∧
      CompactStress (spatialAxes 2) 1 T g (WaveIndex (Fin 3)) := by
  apply (planarFrame _).compactStress_inside (spatialAxes 2) hK hU hKU g hg M hM hs
  intro i hi
  have : i = 0 := by omega
  subst i
  exact hor

/-- In 3D the first two row divergences suffice. -/
theorem compactStress_three {K U : Set (SpaceTime 3)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (g : Fin 3 → Smooth (SpaceTime 3)) (hg : ∀ i, Supported K (g i))
    (M : Fin 3 → Fin 3 → Smooth (SpaceTime 3)) (hM : ∀ i j, Supported K (M i j))
    (hs : ∀ i j, M i j = M j i)
    (hor : ∀ i, i ≠ 2 → (∑ j, (spatialAxes 3).d j (M i j)) = (-2 : ℝ) • g i) :
    ∃ T : Set (SpaceTime 3), IsCompact T ∧ K ⊆ T ∧ T ⊆ U ∧
      CompactStress (spatialAxes 3) 2 T g (WaveIndex (Fin 9)) :=
  (spatialFrame _).compactStress_inside (spatialAxes 3) hK hU hKU g hg M hM hs hor

end
end NavierStokes.Stress
