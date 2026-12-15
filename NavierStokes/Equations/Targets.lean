module

public import NavierStokes.Equations.Weak

/-!
# Acceptance statements for the four theorems

These are propositions. They introduce no axioms and no proofs. In particular
none of the principal PDE conclusions is a parameter to another definition.
The four eventual proofs must have these closed types.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff

namespace NavierStokes

variable {d : ℕ}

/-- Smooth compactly supported real interior control, already extended by zero. -/
def InteriorControl (ω₀ : Set (Point d)) (a b : ℝ) (ζ : SpaceTime d → ℝ) : Prop :=
  ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ioo a b ×ˢ ω₀

namespace Domain

variable (D : Domain d)

/-- Support relative to the whole space-time wall. -/
def wallSupport (w : SpaceTime d → ℝ) : Set (SpaceTime d) :=
  closure {z | z.2 ∈ frontier D.carrier ∧ w z ≠ 0}

/-- Smoothness on the wall via a smooth compactly supported ambient
extension. Only its wall support is constrained to the smaller patch. -/
def SmoothBoundaryControl (Γ₀ : Set (Point d)) (a b : ℝ) (g : ℝ → D.Wall ℝ) : Prop :=
  ∃ w : SpaceTime d → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
    D.wallSupport w ⊆ Ioo a b ×ˢ Γ₀ ∧ ∀ t, ⇑(g t) =ᵐ[D.surface] fun y => w (t,y)

/-- The direct boundary density conclusion for a single initial state,
target, time and tolerance. -/
def BoundaryApproximation (Γ : Set (Point d)) (x y : D.Velocity) (T η : ℝ) : Prop :=
  ∃ (g : ℝ → D.Wall ℝ) (u : D.Path), D.NormalControlled Γ x g u 0 T ∧
    ContinuousWithinAt u (Icc 0 T) T ∧ ‖u T - y‖ < η ∧
    (y ∈ D.VNormal Γ → u T - y ∈ D.V ∧ D.SmallH1 (u T - y) η)

/-- The direct scalar interior density conclusion at one set of data. -/
def InteriorApproximation (ω₀ : Set (Point d)) (e : Point d)
    (x y : D.Velocity) (T η : ℝ) : Prop :=
  ∃ (ζ : SpaceTime d → ℝ) (u : D.Path), InteriorControl ω₀ 0 T ζ ∧
    D.LerayHopf x (scalarForce e ζ) u 0 T ∧ ‖u T - y‖ < η ∧
    (y ∈ D.V → D.SmallH1 (u T - y) η)

end Domain

namespace Targets

/-- Theorem 1.1, including smooth controls on every prescribed subpatch
for initial data with weak zero normal trace. -/
def BoundaryTracking : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ (D : Domain d) (Γ : Set (Point d)), D.IsPatch Γ →
    ∀ (τ T : ℝ), 0 < τ → τ < T → ∀ (x : D.Velocity) (v : D.Path), D.Free v 0 T →
      (x ∈ D.L2Gamma Γ →
        ∃ (g : ℝ → D.Wall ℝ) (u : D.Path), D.NormalControlled Γ x g u 0 T ∧
          ∀ t ∈ Icc τ T, u t = v t) ∧
      (x ∈ D.H → ∀ Γ₀ : Set (Point d), D.IsPatch Γ₀ → Γ₀ ⊆ Γ →
        ∃ (g : ℝ → D.Wall ℝ) (u : D.Path), D.NormalControlled Γ x g u 0 T ∧
          D.SmoothBoundaryControl Γ₀ 0 τ g ∧ ∀ t ∈ Icc τ T, u t = v t)

/-- Theorem 1.2, including strong terminal continuity and, when
applicable, both exact terminal trace and a strict H¹ error bound. -/
def BoundaryDensity : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ (D : Domain d) (Γ : Set (Point d)), D.IsPatch Γ →
    ∀ T : ℝ, 0 < T → ∀ x ∈ D.L2Gamma Γ, ∀ y ∈ D.L2Gamma Γ, ∀ η : ℝ, 0 < η →
      D.BoundaryApproximation Γ x y T η

/-- Theorem 1.3 for each prescribed unit direction and every open
interior control set. Agreement holds at each time of the closed tail. -/
def InteriorTracking : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ (D : Domain d) (e : Point d), ‖e‖ = 1 →
    ∀ ω₀ : Set (Point d), D.IsInteriorControl ω₀ →
      ∀ (τ T : ℝ), 0 < τ → τ < T → ∀ x ∈ D.H, ∀ v : D.Path, D.Free v 0 T →
        ∃ (ζ : SpaceTime d → ℝ) (u : D.Path), InteriorControl ω₀ 0 τ ζ ∧
          D.LerayHopf x (scalarForce e ζ) u 0 T ∧ ∀ t ∈ Icc τ T, u t = v t

/-- Theorem 1.4, with the stronger target norm when the target is in V. -/
def InteriorDensity : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ (D : Domain d) (e : Point d), ‖e‖ = 1 →
    ∀ ω₀ : Set (Point d), D.IsInteriorControl ω₀ →
      ∀ T : ℝ, 0 < T → ∀ x ∈ D.H, ∀ y ∈ D.H, ∀ η : ℝ, 0 < η →
        D.InteriorApproximation ω₀ e x y T η

end Targets
end NavierStokes
