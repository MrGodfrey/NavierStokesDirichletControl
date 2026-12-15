module

public import NavierStokes.Layers.InnerDrives
public import NavierStokes.Stress.RotationSolution
public import NavierStokes.Equations.Rotation

/-! # Prescribed direction and time for homogeneous form data

Rotate the domain, the control set, both endpoint data and the equation.
The rotated-jet isometry preserves the strict H¹ error, including the
zero Dirichlet condition on the endpoint difference. -/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

noncomputable section

open Iteration

variable {d : ℕ} {D E : Domain d} {R : Point d ≃ₗᵢ[ℝ] Point d}
    {Q : Set (Point d)} {e : Point d} {a b η : ℝ} {x : D.Velocity} {v : D.Path}

namespace Turns

theorem small (h : Turns D E R) (hx : x ∈ D.V) (hs : D.SmallH1 x η) :
    E.SmallH1 (h.velocity x) η := by
  obtain ⟨g,hg,he⟩ := hs
  refine ⟨h.deriv g,(h.dirichlet hx.2 hg).1,?_⟩
  have hh : ‖WithLp.toLp 2 (h.velocity x,h.deriv g)‖ = ‖WithLp.toLp 2 (x,g)‖ := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity),WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖h.velocity x‖^2 + ‖h.deriv g‖^2 = ‖x‖^2 + ‖g‖^2
    rw [h.velocity.norm_map,h.deriv.norm_map]
  exact hh.trans_lt he

theorem entry (h : Turns D E R) (hs : InteriorEntry (R.symm ⁻¹' Q) (R e)
    (h.velocity x) (h.velocity ∘ v) a b) : InteriorEntry Q e x v a b := by
  intro ε hε
  obtain ⟨ζ,u,hζ,hu,hm,he⟩ := hs ε hε
  have hv := h.symm.velocity_V hm
  have hi := h.symm.small hm he
  rw [Function.comp_apply,map_sub,h.velocity_inverse] at hv hi
  refine ⟨ζ ∘ cylinderMap R,h.symm.velocity ∘ u,⟨hζ.1.comp (cylinderMap R).contDiff,
    hζ.2.1.comp_homeomorph (cylinderMap R).toHomeomorph,?_⟩,?_,hv,hi⟩
  · change tsupport (ζ ∘ (cylinderMap R).toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro z hz
    have hp : z.1 ∈ Ioo a b ∧ R.symm (R z.2) ∈ Q := hζ.2.2 hz
    exact ⟨hp.1,by simpa using hp.2⟩
  · have hF : force R.symm (scalarForce (R e) ζ) = scalarForce e (ζ ∘ cylinderMap R) := by
      funext z
      change R.symm (ζ (cylinderMap R z) • R e) = _
      rw [map_smul,R.symm_apply_apply]
      rfl
    have H := h.symm.leray hu
    rwa [h.velocity_inverse,hF] at H

end Turns

private theorem entry_of_axis (j : Fin d)
    (h : ∀ (G : Domain d) S, G.IsInteriorControl S → ∀ z ∈ G.V, ∀ u : G.Path, u b ∈ G.V →
      InteriorEntry S (axis j) z u a b)
    (he : ‖e‖ = 1) (hQ : D.IsInteriorControl Q) (hx : x ∈ D.V) (hv : v b ∈ D.V) :
    InteriorEntry Q e x v a b := by
  let R := (ℝ ∙ (e - axis j))ᗮ.reflection
  have heq : R e = axis j := Submodule.reflection_sub (he.trans (by
    simp [axis,EuclideanSpace.single,PiLp.norm_single]))
  obtain ⟨G,hg⟩ := Turns.exists_domain D R
  apply hg.entry
  rw [heq]
  exact h G _ (hg.interior hQ) _ (hg.velocity_V hx) _ (hg.velocity_V hv)

theorem Domain.scalar_entry (hd : d = 2 ∨ d = 3)
    (he : ‖e‖ = 1) (hQ : D.IsInteriorControl Q) (hab : a < b)
    (hx : x ∈ D.V) (hv : v b ∈ D.V) : InteriorEntry Q e x v a b := by
  rcases hd with rfl | rfl
  · exact entry_of_axis 0 (fun G _ hS _ hz _ hu =>
      Stress.Osc.horizontal_entry hS (G.layerDrives (.inl rfl)) hab hz hu) he hQ hx hv
  · exact entry_of_axis 2 (fun G _ hS _ hz _ hu =>
      Stress.Rotation.vertical_interior hS (G.layerDrives (.inr rfl)) hab hz hu) he hQ hx hv

end
end NavierStokes
