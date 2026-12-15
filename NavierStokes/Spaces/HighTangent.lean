module

public import NavierStokes.Potential.Distribution
public import NavierStokes.Spaces.HighGrad

/-!
# Iterated tangential regularity in H¹

The fields are smooth in the ambient space and tangential only on the
wall. Each iterated directional derivative is required to belong to H¹.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

/-- Weak derivative along a spatial vector field. -/
def HasXderiv (X : Point d → Point d) (u : D.ScalarH1) (v : D.Bulk ℝ) : Prop :=
  ⇑v =ᵐ[D.bulk] fun x => ∑ i, X x i * u.val.snd i x

/-- All words of at most n smooth tangential derivatives belong to H¹. -/
def TGrad : ℕ → D.ScalarH1 → Prop
  | 0, _ => True
  | n+1, u => ∀ X : Point d → Point d, ContDiff ℝ ∞ X →
      (∀ x ∈ frontier D.carrier, ⟪D.normal x,X x⟫ = 0) →
      ∃ v : D.ScalarH1, D.HasXderiv X u v.val.fst ∧ TGrad n v

/-- Second-order weak regularity, with no restriction on boundary values. -/
def HasTwoGrad (u : D.ScalarH1) : Prop :=
  ∀ i, ∃ v : D.ScalarH1, v.val.fst = u.val.snd i

end NavierStokes.Domain
