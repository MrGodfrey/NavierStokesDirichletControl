module

public import NavierStokes.Equations.Weak
public import NavierStokes.Spaces.ZeroExtend
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Orthogonal changes of coordinates on domains and L² velocities. -/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff

namespace NavierStokes

noncomputable section

variable {d : ℕ} {D E : Domain d} {R : Point d ≃ₗᵢ[ℝ] Point d}

/-- Orthogonal change of coordinates between two domains. -/
structure Turns (D E : Domain d) (R : Point d ≃ₗᵢ[ℝ] Point d) : Prop where
  carrier : E.carrier = R.symm ⁻¹' D.carrier

namespace Turns

theorem exists_domain (D : Domain d) (R : Point d ≃ₗᵢ[ℝ] Point d) :
    ∃ E, Turns D E R := by
  have he : R.symm ⁻¹' D.carrier = R '' D.carrier := by
    ext y
    exact ⟨fun hy => ⟨_,hy,R.apply_symm_apply y⟩, by
      rintro ⟨x,hx,rfl⟩
      simpa using hx⟩
  refine ⟨⟨R.symm ⁻¹' D.carrier,D.isOpen.preimage R.symm.continuous,
    he.symm ▸ D.connected.image R R.continuous.continuousOn, ?_,
    fun y => R (D.normal (R.symm y)), ?_⟩,⟨rfl⟩⟩
  · rw [he]
    exact (D.compact_closure.image R.continuous).isBounded.subset (image_mono subset_closure)
  have hw : frontier (R.symm ⁻¹' D.carrier) = R.symm ⁻¹' frontier D.carrier :=
    (R.symm.toHomeomorph.preimage_frontier D.carrier).symm
  rw [hw]
  intro y hy
  obtain ⟨U,ρ,ho,hyU,hρ,hU,hN⟩ := D.charts (R.symm y) hy
  refine ⟨R.symm ⁻¹' U,ρ ∘ R.symm,ho.preimage R.symm.continuous,hyU,
    hρ.comp R.symm.contDiff.contDiffOn (fun _ h => h), fun z hz => hU _ hz, ?_⟩
  rintro z ⟨hz,hz'⟩
  obtain ⟨h0,hg,hn⟩ := hN (R.symm z) ⟨hz,hz'⟩
  have hdiff := (hρ.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have heq : gradient (ρ ∘ R.symm) z = R (gradient ρ (R.symm z)) := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨u,rfl⟩ := R.surjective v
    rw [inner_gradient_left,R.inner_map_map,inner_gradient_left,
      (hdiff.hasFDerivAt.comp z R.symm.hasFDerivAt).fderiv]
    change fderiv ℝ ρ _ (R.symm (R u)) = _
    rw [R.symm_apply_apply]
  rw [heq,hn,map_smul,R.norm_map]
  exact ⟨h0,fun h => hg (R.injective (h.trans (map_zero R).symm)),rfl⟩

variable (h : Turns D E R)
include h

theorem symm : Turns E D R.symm := by
  constructor
  rw [h.carrier]
  ext
  simp

theorem interior {S : Set (Point d)} (hS : D.IsInteriorControl S) :
    E.IsInteriorControl (R.symm ⁻¹' S) := by
  refine ⟨hS.1.preimage R.symm.surjective,hS.2.1.preimage R.symm.continuous,?_⟩
  rw [h.carrier]
  exact preimage_mono hS.2.2

theorem measure : MeasurePreserving R D.bulk E.bulk := by
  unfold Domain.bulk
  rw [h.symm.carrier]
  exact R.measurePreserving.restrict_preimage E.isOpen.measurableSet

omit h in
theorem orthogonal (R : Point d ≃ₗᵢ[ℝ] Point d) (i j : Fin d) :
    (∑ k, R (axis i) k * R (axis j) k) = if i = j then 1 else 0 := by
  have hh := R.inner_map_map (axis j) (axis i)
  rw [PiLp.inner_apply] at hh
  simpa [RCLike.inner_apply,axis,EuclideanSpace.inner_single_left,
    EuclideanSpace.single, PiLp.single_apply, eq_comm] using hh

omit h in
theorem transpose (R : Point d ≃ₗᵢ[ℝ] Point d) (i j : Fin d) :
    R.symm (axis i) j = R (axis j) i := by
  have hh := R.inner_map_map (axis j) (R.symm (axis i))
  rw [R.apply_symm_apply,real_inner_comm] at hh
  simpa [axis,EuclideanSpace.inner_single_left] using hh.symm

omit h in
theorem coord (R : Point d ≃ₗᵢ[ℝ] Point d) (x : Point d) (i : Fin d) :
    R x i = ∑ k, R (axis k) i * x k := by
  conv_lhs => rw [← Domain.sum_axis x,map_sum]
  simp [mul_comm]

def velocityL : D.Velocity →L[ℝ] E.Velocity :=
  (R.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 E.bulk) ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ _ h.symm.measure).toContinuousLinearMap

theorem velocityL_ae (u : D.Velocity) :
    ∀ᵐ x ∂E.bulk, h.velocityL u x = R (u (R.symm x)) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving u h.symm.measure,
    R.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp
      (Lp.compMeasurePreserving _ h.symm.measure u)] with x hx hx'
  exact hx'.trans (congrArg R hx)

def velocity : D.Velocity →ₗᵢ[ℝ] E.Velocity where
  toLinearMap := h.velocityL.toLinearMap
  norm_map' u := by
    change ‖h.velocityL u‖ = ‖u‖
    rw [← Real.sqrt_sq (norm_nonneg (h.velocityL u)),← Real.sqrt_sq (norm_nonneg u),
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,
      ← h.symm.measure.integral_comp R.symm.toHomeomorph.measurableEmbedding]
    congr 1
    apply integral_congr_ae
    filter_upwards [h.velocityL_ae u] with x hx
    rw [hx,R.inner_map_map]

theorem velocity_ae (u : D.Velocity) :
    ∀ᵐ x ∂E.bulk, h.velocity u x = R (u (R.symm x)) := h.velocityL_ae u

theorem velocity_inverse (u : D.Velocity) : h.symm.velocity (h.velocity u) = u := by
  apply Lp.ext
  filter_upwards [h.symm.velocity_ae (h.velocity u),
    h.measure.quasiMeasurePreserving.ae (h.velocity_ae u)] with x hx hy
  change h.velocity u (R x) = _ at hy
  change h.symm.velocity (h.velocity u) x = R.symm (h.velocity u (R x)) at hx
  rw [hx,hy,R.symm_apply_apply,R.symm_apply_apply]

end Turns
end
end NavierStokes
