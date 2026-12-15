module

public import NavierStokes.Control.SwitchEquation
import Mathlib.Tactic.Linarith

/-!
# From boundary tracking and affine-lift energy solutions to density

This reduction has the literal goal of Theorem 1.2. All open analytic
inputs are explicit, including Theorem 1.1, local homogeneous existence
from V, concatenation of solutions, and solvability of the lifted problem.
There is no assumption of a prescribed terminal state or switching time.
-/

@[expose] public section

open Set
open NavierStokes.Control

namespace NavierStokes.Targets

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} {x : D.Velocity}

/-- Choose the terminal segment first, then fill the remaining time
*before* the approach trajectory by tracking the zero reference. -/
theorem BoundaryTracking.reach_near (track : BoundaryTracking) (hd : d = 2 ∨ d = 3)
    (hΓ : D.IsPatch Γ) (hx : x ∈ D.L2Gamma Γ) (free : D.LocalFreeOnV)
    (join : Composes (D.NormalReach Γ))
    {F : D.Velocity → D.VDual} (solve : D.RampSolutions Γ F)
    {T : ℝ} (hT : 0 < T) (y : D.Velocity) (hy : y ∈ D.VNormal Γ)
    (η : ℝ) (hη : 0 < η) :
    ∃ u, D.NormalReach Γ T x u ∧ dist u y < η ∧
      (u-y ∈ D.V ∧ D.SmallH1 (u-y) η) := by
  have hhalf := half_pos hT
  obtain ⟨ρ,hρ,hswitch⟩ := solve.switch y hy η (T/2) hη hhalf
  obtain ⟨a,ha,ha',v,hv,hmove,hclose⟩ :=
    track.short hd hΓ free (D.projectV_mem y) hhalf hρ
  obtain ⟨b,hb,hb',u,hchange,he,htrace⟩ := hswitch v hv hclose
  have hw : 0 < T - (a+b) := by linarith
  have full := join hw (add_pos ha hb) (track.stop hd hΓ hx hw) (join ha hb hmove hchange)
  rw [sub_add_cancel] at full
  exact ⟨u,full,he,htrace⟩

/-- The strong terminal value and the strict H¹ conclusion refer to the
same trajectory and the same time. -/
theorem BoundaryTracking.approximation (track : BoundaryTracking) (hd : d = 2 ∨ d = 3)
    (hΓ : D.IsPatch Γ) (hx : x ∈ D.L2Gamma Γ) (free : D.LocalFreeOnV)
    (join : Composes (D.NormalReach Γ))
    {F : D.Velocity → D.VDual} (solve : D.RampSolutions Γ F)
    {T : ℝ} (hT : 0 < T) {y : D.Velocity} (hy : y ∈ D.L2Gamma Γ)
    {η : ℝ} (hη : 0 < η) : D.BoundaryApproximation Γ x y T η := by
  rw [← track.normal_dense hd hΓ] at hy
  obtain ⟨w,⟨g,u,hu,hc,hw⟩,he,htrace⟩ :=
    extend_target (P := D.NormalReach Γ T x)
      (extra := fun u y η => u-y ∈ D.V ∧ D.SmallH1 (u-y) η)
      (track.reach_near hd hΓ hx free join solve hT) hy hη
  subst w
  rw [dist_eq_norm] at he
  exact ⟨g,u,hu,hc,he,htrace⟩

/-- Theorem 1.2 conditional on the remaining analytical theorems. -/
theorem boundaryDensity_of_tracking (track : BoundaryTracking)
    (free : ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ D : Domain d, D.LocalFreeOnV)
    (join : ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ (D : Domain d) (Γ : Set (Point d)),
      D.IsPatch Γ → Composes (D.NormalReach Γ))
    (solve : ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ (D : Domain d) (Γ : Set (Point d)),
      D.IsPatch Γ → ∃ F : D.Velocity → D.VDual, D.RampSolutions Γ F) :
    BoundaryDensity := by
  intro d hd D Γ hΓ T hT x hx y hy η hη
  obtain ⟨F,hF⟩ := solve d hd D Γ hΓ
  exact track.approximation hd hΓ hx (free d hd D) (join d hd D Γ hΓ) hF hT hy hη

end NavierStokes.Targets
