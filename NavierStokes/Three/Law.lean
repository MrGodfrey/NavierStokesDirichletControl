module

public import NavierStokes.Three.Gap

/-! Physical response on arbitrary smooth reference windows. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

def GapLaw (D : Domain 3) (Q : Set (Point 3)) : Prop :=
  ∀ (G : Background 3) (s t : ℝ), s < t → HasCompactSupport G.field →
    (∀ τ ∈ Icc s t, ∀ x ∈ D.carrier, Piola.div (fun y => G.field (τ,y)) x = 0) →
    (∀ τ ∈ Icc s t, ∀ x ∈ frontier D.carrier, G.field (τ,x) = 0) →
    ∀ {ι J : Type} [Fintype ι] [Fintype J] (M : Exterior D Q ι) (T : D.TubeWidth)
      (l : J → ℕ), Function.Injective l → (∀ i, 0 < l i) → Three.StrongGap G M T l s t

end NavierStokes.Three
