module

public import NavierStokes.Equations.RotationMomentum

/-! Orthogonal covariance of Leray–Hopf solutions with given pressure witnesses. -/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff

namespace NavierStokes

noncomputable section

variable {d : ℕ} {D E : Domain d} {R : Point d ≃ₗᵢ[ℝ] Point d}

namespace Turns

variable (h : Turns D E R)

open Domain

variable {a b : ℝ} {x : D.Velocity} {u : D.Path} {f : Force d}

theorem power (u : D.Path) (f : Force d) :
    E.power (h.velocity ∘ u) (force R f) = D.power u f := by
  funext t
  rw [Domain.power,Domain.power,← h.measure.integral_comp R.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [h.velocity_image (u t)] with x hx
  rw [Function.comp_apply,hx,force_image,R.inner_map_map]

theorem energy {g : ℝ → D.Derivs (Point d)} (he : D.EnergyFrom u g f a b) :
    E.EnergyFrom (h.velocity ∘ u) (h.deriv ∘ g) (force R f) a b := by
  intro t ht
  simpa only [Function.comp_apply,h.velocity.norm_map,h.deriv.norm_map,h.power] using he t ht

theorem leray (hu : D.LerayHopf x f u a b) :
    E.LerayHopf (h.velocity x) (force R f) (h.velocity ∘ u) a b := by
  refine ⟨congrArg h.velocity hu.initial,
    h.velocity.continuous.continuousAt.comp_continuousWithinAt hu.strong_initial,
    ?_,fun t ht => h.velocity_H (hu.values t ht),h.velocity.toContinuousLinearMap.comp_memLp' hu.bounded,
    hu.dirichlet.mono fun t ht => h.velocity_V ht,?_,?_,by rw [h.power]; exact hu.work,?_⟩
  · intro y
    have he := hu.weak (h.symm.velocity y)
    apply he.congr
    intro t _
    change ⟪h.velocity (u t),y⟫ = _
    exact (congrArg (fun w => ⟪h.velocity (u t),w⟫) (h.symm.velocity_inverse y).symm).trans
      (h.velocity.inner_map_map _ _)
  · obtain ⟨p,hp⟩ := hu.momentum
    exact ⟨_,h.momentum hp⟩
  · filter_upwards [hu.spatial_work] with t ht
    apply (h.measure.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mp
    apply ht.congr
    filter_upwards [h.velocity_image (u t)] with x hx
    simp only [Function.comp_apply,hx,force_image,R.inner_map_map]
  · obtain ⟨g,⟨hm,hg,hd⟩,he,ha⟩ := hu.energy
    refine ⟨h.deriv ∘ g,⟨h.velocity.toContinuousLinearMap.comp_memLp' hm,
      h.deriv.toContinuousLinearMap.comp_memLp' hg,?_⟩,h.energy he,ha.mono fun s hs => h.energy hs⟩
    filter_upwards [hu.dirichlet,hd] with t ht hg'
    exact (h.dirichlet ht.2 hg').1

theorem free (hu : D.Free u a b) : E.Free (h.velocity ∘ u) a b := by
  have he : force R 0 = 0 := funext fun _ => map_zero R
  have hl := h.leray hu
  rw [he] at hl
  exact hl

end Turns
end
end NavierStokes
