module

public import NavierStokes.Spaces.LinearTrace
public import NavierStokes.Spaces.ClosedGraph

/-!
# The closed Sobolev graph of solenoidal zero-trace fields

The graph carries the inhomogeneous H¹ norm. The algebraic subspace
`VSpace` of L² still carries its inherited L² norm. In particular the
equivalence between these two models is only asserted to be linear.
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

/-- Jets satisfying the weak gradient identity, approximation by interior
smooth jets, and the ambient solenoidal test condition on the value. -/
def VGraph : Submodule ℝ (D.Jet (Point d)) :=
  D.gradientGraph (Point d) ⊓ (D.compactJetSpace (Point d)).topologicalClosure ⊓
    (D.solenoidal univ).comap (WithLp.fstₗ 2 ℝ D.Velocity (D.Derivs (Point d)))

theorem mem_VGraph_iff (z : D.Jet (Point d)) :
    z ∈ D.VGraph ↔ z.fst ∈ D.V ∧ D.HasGrad z.fst z.snd := by
  change (D.HasGrad z.fst z.snd ∧ z ∈ closure (D.compactJets (Point d))) ∧ z.fst ∈ D.H ↔ _
  constructor
  · rintro ⟨⟨hg, hc⟩, h⟩
    exact ⟨⟨h, z.snd, hg, hc⟩, hg⟩
  · rintro ⟨⟨h, g, hg, hc⟩, hz⟩
    rw [hg.unique hz] at hc
    exact ⟨⟨hz, hc⟩, h⟩

theorem VGraph_isClosed : IsClosed (D.VGraph : Set (D.Jet (Point d))) := by
  have hp := D.isClosed_H.preimage (WithLp.fstL 2 ℝ D.Velocity (D.Derivs (Point d))).continuous
  exact ((D.gradientGraph_isClosed (Point d)).inter
    (isClosed_closure (s := D.compactJets (Point d)))).inter hp

instance VGraph_complete : CompleteSpace D.VGraph :=
  completeSpace_coe_iff_isComplete.mpr D.VGraph_isClosed.isComplete

theorem VSpace_hasGrad (u : D.VSpace) : ∃ g, D.HasGrad (u : D.Velocity) g := by
  have hu : (u : D.Velocity) ∈ D.V := u.property
  obtain ⟨g, hg, _⟩ := hu.2
  exact ⟨g, hg⟩

/-- Weak gradient on the physical velocity subspace. -/
def VGradient : D.VSpace →ₗ[ℝ] D.Derivs (Point d) where
  toFun u := (D.VSpace_hasGrad u).choose
  map_add' u v := (D.VSpace_hasGrad (u + v)).choose_spec.unique
    ((D.VSpace_hasGrad u).choose_spec.add (D.VSpace_hasGrad v).choose_spec)
  map_smul' c u := (D.VSpace_hasGrad (c • u)).choose_spec.unique
    ((D.VSpace_hasGrad u).choose_spec.smul c)

theorem hasGrad_VGradient (u : D.VSpace) : D.HasGrad (u : D.Velocity) (D.VGradient u) :=
  (D.VSpace_hasGrad u).choose_spec

/-- Every physical velocity in V determines exactly one point of its graph. -/
def VGraphEquiv : D.VSpace ≃ₗ[ℝ] D.VGraph where
  toFun u := ⟨WithLp.toLp 2 ((u : D.Velocity), D.VGradient u),
    (D.mem_VGraph_iff _).mpr ⟨u.property, D.hasGrad_VGradient u⟩⟩
  invFun z := ⟨z.val.fst, ((D.mem_VGraph_iff z.val).mp z.property).1⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    have hz := (D.mem_VGraph_iff z.val).mp z.property
    exact congrArg (fun g => WithLp.toLp 2 (z.val.fst, g))
      ((D.hasGrad_VGradient ⟨z.val.fst, hz.1⟩).unique hz.2)
  map_add' u v := by
    apply Subtype.ext
    exact congrArg (fun g => WithLp.toLp 2 ((u : D.Velocity) + (v : D.Velocity), g))
      (map_add D.VGradient u v)
  map_smul' c u := by
    apply Subtype.ext
    exact congrArg (fun g => WithLp.toLp 2 (c • (u : D.Velocity), g)) (map_smul D.VGradient c u)

theorem smallH1_iff_VGraph_norm (u : D.VSpace) (η : ℝ) :
    D.SmallH1 (u : D.Velocity) η ↔ ‖D.VGraphEquiv u‖ < η :=
  smallH1_iff (D.hasGrad_VGradient u) η

end NavierStokes.Domain
