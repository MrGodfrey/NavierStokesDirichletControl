module

public import NavierStokes.Spaces.NormalGraph

/-!
# Hilbert structure on the nested normal graph

Specify the ambient graph explicitly so the inherited inner product is
available to downstream operator and spectral constructions.
-/

@[expose] public section

noncomputable section

namespace NavierStokes.Domain

open Set
open scoped RealInnerProductSpace

variable {d : ℕ} (D : Domain d) (Γ : Set (Point d))

instance normalGraphInnerProduct : InnerProductSpace ℝ (D.NormalGraph Γ) :=
  @Submodule.innerProductSpace ℝ (↥(D.gradientGraph (Point d))) _ _ _ (D.NormalGraph Γ)

theorem normalGraph_inner (x z : D.NormalGraph Γ) :
    ⟪x, z⟫ = ⟪D.normalEmbed Γ x, D.normalEmbed Γ z⟫ + ⟪x.val.val.snd, z.val.val.snd⟫ := rfl

theorem normalGraph_norm_sq (x : D.NormalGraph Γ) :
    ‖x‖ ^ 2 = ‖D.normalEmbed Γ x‖ ^ 2 + ‖x.val.val.snd‖ ^ 2 := by
  exact (real_inner_self_eq_norm_sq x).symm.trans ((D.normalGraph_inner Γ x x).trans
    (congrArg₂ (· + ·) (real_inner_self_eq_norm_sq _) (real_inner_self_eq_norm_sq _)))

end NavierStokes.Domain
