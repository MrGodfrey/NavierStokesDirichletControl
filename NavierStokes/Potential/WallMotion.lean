module

public import NavierStokes.Spaces.Flatten

/-!
# Smooth deformations preserving the fluid domain
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ}

/-- The identity at parameter zero, with global regularity and exact
preservation of the domain for all sufficiently small parameters. -/
structure WallMotion (D : Domain d) where
  phi : Point d → Point d → Point d
  smooth : ContDiff ℝ ∞ phi.uncurry
  zero : ∀ y, phi 0 y = y
  regular : ∀ᶠ p in 𝓝 (0 : Point d), Function.Bijective (phi p) ∧
    ContDiff ℝ ∞ (Function.invFun (phi p)) ∧ (∀ y, 0 < (fderiv ℝ (phi p) y).det) ∧
    Set.BijOn (phi p) D.carrier D.carrier

end NavierStokes.Domain
