module

public import NavierStokes.Linear.Classical
public import NavierStokes.Observability.Weights

/-!
# The time-weighted regularity estimate used to absorb pressure traces

The two end times of the subinterval are free. The cost threshold is
uniform over all subintervals of a fixed smooth background.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Observability

variable {d : ℕ}

def Background.shift (B : Background d) (a : ℝ) : Background d where
  field := fun z => B.field (z.1+a,z.2)
  smooth := B.smooth.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)

def Background.onSlab (B : Background d) (a l : ℝ) : Background d :=
  (B.shift a).reverse 0 l

structure Jets (D : Domain d) where
  u : ℝ → D.vectorSobolev 3
  p : ℝ → D.sobolev 3
  ut : ℝ → D.vectorSobolev 2
  pt : ℝ → D.sobolev 1

namespace Jets

variable {D : Domain d}

structure Represents [NeZero d] (J : Jets D) (B : Background d) (w : ℝ → D.VGraph)
    (l : ℝ) : Prop where
  u_cont : ContinuousOn J.u (Ioo 0 l)
  p_cont : ContinuousOn J.p (Ioo 0 l)
  ut_cont : ContinuousOn J.ut (Ioo 0 l)
  pt_cont : ContinuousOn J.pt (Ioo 0 l)
  u_eq : ∀ t ∈ Ioo 0 l, D.vectorSobolevEmbed 3 (J.u t) = D.massInclusion (w t)
  p_eq : ∀ t ∈ Ioo 0 l,
    ⇑(D.sobolevEmbed 3 (J.p t)) =ᵐ[D.bulk] fun x => B.pressure D w (t,x)
  ut_eq : ∀ t ∈ Ioo 0 l, ∀ᵐ x ∂D.bulk, ∀ i,
    D.vectorSobolevEmbed 2 (J.ut t) x i = deriv (fun r => Background.velocity D w (r,x) i) t
  pt_eq : ∀ t ∈ Ioo 0 l, ∀ᵐ x ∂D.bulk,
    D.sobolevEmbed 1 (J.pt t) x = deriv (fun r => B.pressure D w (r,x)) t

def energy (J : Jets D) (t : ℝ) : ℝ :=
  ‖J.u t‖^2 + ‖J.p t‖^2 + ‖J.ut t‖^2 + ‖J.pt t‖^2

def weighted (J : Jets D) (κ L l t : ℝ) : ℝ :=
  let r := q (scale κ l) l t
  Real.exp (-2 * A L r 0) / r^2 * J.energy t

end Jets

def weightedMass {D : Domain d} (w : ℝ → D.VGraph) (κ L l t : ℝ) : ℝ :=
  let r := q (scale κ l) l t
  Real.exp (-2 * A L r 0) * r^3 * ‖D.massInclusion (w t)‖^2

def Background.Weighted (B : Background d) (D : Domain d) [NeZero d] (a₀ b₀ : ℝ) : Prop :=
  ∀ ε > 0, ∀ L : ℝ, 8 ≤ L → ∃ κ₀ : ℝ, 272 ≤ κ₀ ∧
    ∀ κ : ℝ, κ₀ ≤ κ → ∀ a l : ℝ, a₀ ≤ a → a+l ≤ b₀ → l ∈ Ioc 0 1 →
    ∀ y w e, Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion ((B.onSlab a l).backward D) 0 l y 0 w e →
    ∃ J : Jets D, J.Represents (B.onSlab a l) w l ∧
      IntegrableOn (J.weighted κ L l) (Ioc 0 l) ∧
      (∫ t in Ioc 0 l, J.weighted κ L l t) ≤ ε * ∫ t in Ioc 0 l, weightedMass w κ L l t

end NavierStokes.Linear
