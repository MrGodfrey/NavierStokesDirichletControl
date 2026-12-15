module

public import NavierStokes.NormalWave.ProjectionSolve
public import NavierStokes.Layers.OuterBernoulli

/-! # The harmonic and projected profiles of the normal oscillation -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

def adv (U V : SpaceTime d → Point d) (z : SpaceTime d) :=
  fderiv ℝ U z (0,V z)

def mix (U V : SpaceTime d → Point d) := adv U V + adv V U

def BoundOn (D : Domain d) (J : Set ℝ) (k : ℕ) (U : SpaceTime d → Point d) (M : ℝ) :=
  ∀ t ∈ J, ∀ x ∈ closure D.carrier, JetBound k U (t,x) M

def Anti (A : ℝ → SpaceTime d → Point d) := ∀ θ, A (θ + Real.pi) = -A θ

structure Profile (D : Domain d) (J : Set ℝ) (k : ℕ) (B : ℝ)
    (A : ℝ → SpaceTime d → Point d) : Prop where
  smooth : ContDiff ℝ ∞ A.uncurry
  off : ∀ θ, Quiet D J (A θ)
  bound : ∀ θ, OnClosure D k (A θ) B
  div : ∀ θ t, ∀ x ∈ D.carrier, Piola.div (sectionAt (A θ) t) x = 0

structure Harmonic (D : Domain d) (J : Set ℝ) (k : ℕ) (B : ℝ)
    (A : ℝ → SpaceTime d → Point d) (p : ℝ → SpaceTime d → ℝ) : Prop
    extends Profile D J k B A where
  pressure : ContDiff ℝ ∞ p.uncurry
  grad : ∀ θ t, ∀ x ∈ D.carrier, gradient (sectionAt (p θ) t) x = A θ (t,x)

structure Corrects (D : Domain d) (J : Set ℝ) (k : ℕ) (B : ℝ)
    (U : SpaceTime d → Point d) (A H : ℝ → SpaceTime d → Point d)
    (q : ℝ → SpaceTime d → ℝ) : Prop extends Profile D J k B H where
  pressure : ContDiff ℝ ∞ q.uncurry
  anti : Anti H
  tangent : ∀ θ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,H θ (t,x)⟫ = 0
  fast : ∀ θ t, ∀ x ∈ D.carrier, HasDerivAt (fun r => H r (t,x))
    (gradient (sectionAt (q θ) t) x - mix U (A θ) (t,x)) θ

/-- The leading profile is `a + δ BΘ`, while the remaining harmonic terms
are split as `L = BWlin`, `W = BV₀ + √δ BWcub`. The single correction
`H = c₁ + δ c₂` cancels both interactions with the slow velocity. -/
structure Data (D : Domain d) (J : Set ℝ) (k : ℕ) (M B : ℝ)
    (U : SpaceTime d → Point d) (A L W H : ℝ → SpaceTime d → Point d)
    (πA πL πW q : ℝ → SpaceTime d → ℝ) : Prop where
  compact : IsCompact J
  smooth : ContDiff ℝ ∞ U
  bound : BoundOn D J (k+2) U M
  leading : Harmonic D J (k+2) (M*B) A πA
  linear : Harmonic D J (k+2) (M*B) L πL
  higher : Harmonic D J (k+2) (M*B^2) W πW
  correction : Corrects D J (k+2) (M*B) U A H q
  oddA : Anti A
  oddL : Anti L

def run {E : Type*} (δ : ℝ) (F : ℝ → SpaceTime d → E) (z : SpaceTime d) :=
  F (z.1 / δ^2) z

def harmonicPart {E : Type*} [Add E] [SMul ℝ E] (δ : ℝ)
    (A L W : ℝ → SpaceTime d → E) :=
  (Real.sqrt δ)⁻¹ • run δ A + (δ * Real.sqrt δ) • run δ L + δ • run δ W

def velocity (δ : ℝ) (A L W H : ℝ → SpaceTime d → Point d) :=
  harmonicPart δ A L W + (δ * Real.sqrt δ) • run δ H

end NavierStokes.NormalOuter
