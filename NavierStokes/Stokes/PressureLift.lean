module

public import NavierStokes.Stokes.PressureBoundary
public import NavierStokes.Potential.Second
public import NavierStokes.Spaces.TangentDensity

/-! # A bounded right inverse for divergence on H¹₀ -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)

/-- Subtract a solenoidal tangential extension from the Neumann gradient. -/
theorem divergence_surjective : Function.Surjective D.divergence := by
  intro f
  let u := D.vectorize (D.neumann f.val).val.snd
  obtain ⟨g,hg⟩ := D.vectorize_h1 _ (D.neumann_h2 f.val)
  obtain ⟨a,ha⟩ := hg.exists_trace
  have hu : D.HasTrace u a := ⟨g,hg,ha⟩
  obtain ⟨v,hv,ht⟩ := D.lift_tangent hu
  rw [D.neumann_zero_normal f.val hu,map_zero,sub_zero] at ht
  obtain ⟨q,hq⟩ := ht.h1
  have hz : D.HasTrace (u-v) 0 := by simpa using hu.sub ht
  have hq0 : D.traceDerivs q = 0 := by
    apply Lp.ext
    exact (D.traceDerivs_ae q).trans ((ht.weakDiv_zero hq (D.divFree_of_mem_H hv)).trans
      (Lp.coeFn_zero ℝ 2 D.bulk).symm)
  refine ⟨⟨WithLp.toLp 2 (u-v,g-q),hz.compact_density (hg.sub hq)⟩,Subtype.ext ?_⟩
  change D.traceDerivs (g-q) = f.val
  rw [map_sub,hq0,sub_zero,D.neumann_divergence f.val hg,D.centered_eq f.property]

theorem exists_orthogonal_section {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (T : X →L[ℝ] Y) (h : Function.Surjective T) :
    ∃ L : Y →L[ℝ] X, ∀ y, T (L y) = y ∧ ∀ x, T x = 0 → ⟪x,L y⟫ = 0 := by
  let K := T.ker
  let : CompleteSpace K := completeSpace_coe_iff_isComplete.mpr T.isClosed_ker.isComplete
  let : CompleteSpace Kᗮ := completeSpace_coe_iff_isComplete.mpr K.isClosed_orthogonal.isComplete
  let S := T.domRestrict Kᗮ
  have hi : S.toLinearMap.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    change z = 0
    exact (Subtype.ext ((Submodule.disjoint_def.mp
      K.orthogonal_disjoint) z.val (show z.val ∈ K from hz) z.property))
  have hs : S.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨x,rfl⟩ := h y
    refine ⟨⟨x - K.starProjection x,Submodule.sub_starProjection_mem_orthogonal _⟩,?_⟩
    have hz : T (K.starProjection x) = 0 := (K.orthogonalProjectionOnto x).property
    change T (x - K.starProjection x) = _
    rw [map_sub,hz,sub_zero]
  let e := ContinuousLinearEquiv.ofBijective S hi hs
  exact ⟨Kᗮ.subtypeL ∘L e.symm.toContinuousLinearMap,fun y =>
    ⟨e.apply_symm_apply y,(Submodule.mem_orthogonal K _).mp (e.symm y).property⟩⟩

def divLift : D.MeanZero →L[ℝ] D.H10Graph :=
  (@exists_orthogonal_section D.H10Graph D.MeanZero _
    (@Submodule.innerProductSpace ℝ (D.Jet (Point d)) _ _ _ D.H10Graph) _ _ _ _
    D.divergence D.divergence_surjective).choose

@[simp] theorem divergence_divLift (f : D.MeanZero) : D.divergence (D.divLift f) = f :=
  ((@exists_orthogonal_section D.H10Graph D.MeanZero _
    (@Submodule.innerProductSpace ℝ (D.Jet (Point d)) _ _ _ D.H10Graph) _ _ _ _
    D.divergence D.divergence_surjective).choose_spec f).1

theorem divLift_orthogonal (f : D.MeanZero) : ∀ z, D.divergence z = 0 → ⟪z,D.divLift f⟫ = 0 :=
  ((@exists_orthogonal_section D.H10Graph D.MeanZero _
    (@Submodule.innerProductSpace ℝ (D.Jet (Point d)) _ _ _ D.H10Graph) _ _ _ _
    D.divergence D.divergence_surjective).choose_spec f).2

theorem divLift_bound (f : D.MeanZero) : ‖D.divLift f‖ ≤ ‖D.divLift‖ * ‖f‖ :=
  D.divLift.le_opNorm f

end NavierStokes.Domain
