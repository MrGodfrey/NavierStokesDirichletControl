module

public import NavierStokes.Equations.RotationLeray
public import NavierStokes.Equations.PreparedTracking

/-! Reduction of interior tracking in any unit direction to one fixed coordinate axis. -/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff

namespace NavierStokes

noncomputable section

variable {d : ℕ} {D E : Domain d} {R : Point d ≃ₗᵢ[ℝ] Point d}

namespace Turns

variable (h : Turns D E R)

open Domain

theorem prepared {Q : Set (Point d)} {e : Point d}
    (S : E.InteriorFromV (R.symm ⁻¹' Q) (R e)) (h : Turns D E R) :
    D.InteriorFromV Q e := by
  intro a τ T ha hτ hT x hx v hv hva hV
  obtain ⟨ζ,u,hζ,hu,ht⟩ := S a τ T ha hτ hT _ (h.velocity_V hx) _
    (h.free hv) (h.free hva) (h.velocity_V hV)
  refine ⟨ζ ∘ cylinderMap R,h.symm.velocity ∘ u,⟨hζ.1.comp (cylinderMap R).contDiff,
    hζ.2.1.comp_homeomorph (cylinderMap R).toHomeomorph,?_⟩,?_,?_⟩
  · change tsupport (ζ ∘ (cylinderMap R).toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro z hz
    have he : z.1 ∈ Ioo a τ ∧ R.symm (R z.2) ∈ Q := hζ.2.2 hz
    exact ⟨he.1,by simpa using he.2⟩
  · have he : force R.symm (scalarForce (R e) ζ) = scalarForce e (ζ ∘ cylinderMap R) := by
      funext z
      change R.symm (ζ (cylinderMap R z) • R e) = _
      rw [map_smul,R.symm_apply_apply]
      rfl
    have H := h.symm.leray hu
    rw [h.velocity_inverse,he] at H
    exact H
  · intro t htime
    rw [Function.comp_apply,ht t htime,Function.comp_apply,h.velocity_inverse]

end Turns

namespace Targets

open scoped InnerProductSpace

theorem prepared_of_axis (j : Fin d)
    (S : ∀ (D : Domain d) Q, D.IsInteriorControl Q → D.InteriorFromV Q (axis j))
    (D : Domain d) (e : Point d) (he : ‖e‖ = 1) (Q : Set (Point d))
    (hQ : D.IsInteriorControl Q) : D.InteriorFromV Q e := by
  let R := (ℝ ∙ (e - axis j))ᗮ.reflection
  have heq : R e = axis j := Submodule.reflection_sub (he.trans (by
    simp [axis,EuclideanSpace.single,PiLp.norm_single]))
  obtain ⟨E,h⟩ := Turns.exists_domain D R
  apply Turns.prepared _ h
  rw [heq]
  exact S E _ (h.interior hQ)

theorem tracking_of_axis (hd : d = 2 ∨ d = 3) (j : Fin d)
    (S : ∀ (D : Domain d) Q, D.IsInteriorControl Q → D.InteriorFromV Q (axis j))
    (D : Domain d) (e : Point d) (he : ‖e‖ = 1) (Q : Set (Point d))
    (hQ : D.IsInteriorControl Q) (τ T : ℝ) (hτ : 0 < τ) (hT : τ < T)
    (x : D.Velocity) (hx : x ∈ D.H) (v : D.Path) (hv : D.Free v 0 T) :
    ∃ (ζ : SpaceTime d → ℝ) (u : D.Path), InteriorControl Q 0 τ ζ ∧
      D.LerayHopf x (scalarForce e ζ) u 0 T ∧ ∀ t ∈ Icc τ T, u t = v t :=
  (prepared_of_axis j S D e he Q hQ).track hd hτ hT hx hv

theorem interiorTracking_of_axes (j : Fin 2) (k : Fin 3)
    (S₂ : ∀ (D : Domain 2) Q, D.IsInteriorControl Q → D.InteriorFromV Q (axis j))
    (S₃ : ∀ (D : Domain 3) Q, D.IsInteriorControl Q → D.InteriorFromV Q (axis k)) :
    InteriorTracking := by
  intro d hd
  rcases hd with rfl | rfl
  · exact tracking_of_axis (.inl rfl) j S₂
  · exact tracking_of_axis (.inr rfl) k S₃

end Targets
end
end NavierStokes
