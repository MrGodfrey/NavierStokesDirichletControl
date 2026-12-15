module

public import NavierStokes.Examples.DomainAudit
public import NavierStokes.Control.MixedWall
public import NavierStokes.Stokes.PressureDensity

/-!
# Two independent descriptions of the boundary spaces

The Sobolev trace space on a smooth wall is the image of H¹, with its
quotient norm. Realize each class by its minimum-norm extension. This
gives a Hilbert space and a continuous injection into L² of the wall.
The lifting formulation of TimeTraceHalf then agrees with square
integrability into this Hilbert space. For a solenoidal L² velocity
the weak normal trace is a continuous functional on the same space.
These checks use no controllability assumption.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Review

variable {d : ℕ} [NeZero d] (D : Domain d)

section
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y)

private theorem projection_same (z : X) :
    T (T.kerᗮ.starProjection z) = T z := by
  let K := T.ker
  let : CompleteSpace K := completeSpace_coe_iff_isComplete.mpr T.isClosed_ker.isComplete
  have h : T (K.starProjection z) = 0 := (K.orthogonalProjectionOnto z).property
  change T (Kᗮ.starProjection z) = _
  rw [Submodule.starProjection_orthogonal_val,map_sub,h,sub_zero]

end

/-- The orthogonal representative of H¹/H¹₀. -/
def Half : Submodule ℝ (D.gradientGraph ℝ) :=
  @Submodule.orthogonal ℝ (D.gradientGraph ℝ) _ _ _ (D.traceMap ℝ).ker

instance halfInner : InnerProductSpace ℝ (Half D) :=
  @Submodule.innerProductSpace ℝ (↥(D.gradientGraph ℝ)) _ _ _ (Half D)

instance halfNormed : NormedSpace ℝ (Half D) := (halfInner D).toNormedSpace

theorem halfClosed : IsClosed (Half D : Set (D.gradientGraph ℝ)) := by
  change IsClosed {z : D.gradientGraph ℝ | ∀ y ∈ (D.traceMap ℝ).ker, ⟪y,z⟫ = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq
    (continuous_const.inner continuous_id) continuous_const

instance halfComplete : CompleteSpace (Half D) :=
  completeSpace_coe_iff_isComplete.mpr (halfClosed D).isComplete

/-- The actual scalar value on the wall, as a surface L² class. -/
def onWall : Half D →L[ℝ] D.Wall ℝ :=
  (D.traceMap ℝ).domRestrict (Half D)

/-- Quotient projection. -/
def halfTrace : D.gradientGraph ℝ →L[ℝ] Half D :=
  @Submodule.orthogonalProjectionOnto ℝ (↥(D.gradientGraph ℝ)) _ _ _ (Half D) _

theorem onWall_injective : Function.Injective (onWall D) := by
  intro x y h
  have hk : (x-y).val ∈ (D.traceMap ℝ).ker := by
    change onWall D (x-y) = 0
    rw [map_sub, h, sub_self]
  have hz : (x-y).val = 0 := Submodule.disjoint_def.mp
    (@Submodule.orthogonal_disjoint ℝ (D.gradientGraph ℝ) _ _ _ (D.traceMap ℝ).ker) _ hk (x-y).property
  exact sub_eq_zero.mp (Subtype.ext hz)

theorem onWall_halfTrace (z : D.gradientGraph ℝ) :
    onWall D (halfTrace D z) = D.traceMap ℝ z := by
  exact @projection_same (D.gradientGraph ℝ) (D.Wall ℝ) _ _ _ _ _ (D.traceMap ℝ) z

/-- Equality with the trace of any extension, regardless of its norm. -/
theorem halfTrace_iff (z : D.gradientGraph ℝ) (q : Half D) :
    halfTrace D z = q ↔ D.HasTrace z.val.fst (onWall D q) := by
  rw [Domain.hasTrace_iff_traceMap z, ← onWall_halfTrace D z, (onWall_injective D).eq_iff]

theorem trace_norm_le (z : D.gradientGraph ℝ) : ‖halfTrace D z‖ ≤ ‖z‖ := by
  let y := halfTrace D z
  have hk : z - y.val ∈ (D.traceMap ℝ).ker := by
    change D.traceMap ℝ (z - y.val) = 0
    rw [map_sub,sub_eq_zero]
    exact (onWall_halfTrace D z).symm
  have he : ⟪z - y.val, y.val⟫ = 0 := y.property _ hk
  rw [inner_sub_left,sub_eq_zero,real_inner_self_eq_norm_mul_norm] at he
  change ‖y.val‖ ≤ ‖z‖
  by_cases hy : y.val = 0
  · simp [hy]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy)).mp
  rw [← he]
  exact real_inner_le_norm z y.val

/-- The norm really is the minimum over all H¹ extensions. -/
theorem minimum_extension (q : Half D) :
    IsLeast {r : ℝ | ∃ z : D.gradientGraph ℝ, D.HasTrace z.val.fst (onWall D q) ∧ ‖z‖ = r} ‖q‖ := by
  refine ⟨⟨q.val, Domain.hasTrace_traceMap q.val, (Submodule.norm_coe q)⟩, ?_⟩
  rintro r ⟨z,hz,rfl⟩
  rw [← (halfTrace_iff D z q).mpr hz]
  exact trace_norm_le D z

/-- The trace-space characterization is equivalent to the lifting
definition, with the same control as a surface class almost everywhere. -/
theorem timeTraceHalf_iff (g : ℝ → D.Wall ℝ) (a b : ℝ) :
    D.TimeTraceHalf g a b ↔
      ∃ q : ℝ → Half D, MemLp q 2 (timeMeasure a b) ∧
        (fun t => onWall D (q t)) =ᵐ[timeMeasure a b] g := by
  constructor
  · rintro ⟨_,v,w,hv,hg⟩
    let L := (WithLp.prodContinuousLinearEquiv 2 ℝ (D.Bulk ℝ) (D.Derivs ℝ)).symm
    have h₁ := (ContinuousLinearMap.inl ℝ (D.Bulk ℝ) (D.Derivs ℝ)).comp_memLp' hv.1
    have h₂ := (ContinuousLinearMap.inr ℝ (D.Bulk ℝ) (D.Derivs ℝ)).comp_memLp' hv.2.1
    have hp : MemLp (fun t => (v t,w t)) 2 (timeMeasure a b) := by
      refine (h₁.add h₂).ae_eq (Eventually.of_forall fun t => ?_)
      change (v t, (0 : D.Derivs ℝ)) + (0, w t) = _
      simp
    let P := (D.gradientGraph ℝ).orthogonalProjectionOnto
    let z := fun t => P (WithLp.toLp 2 (v t,w t))
    have hz : MemLp z 2 (timeMeasure a b) :=
      P.comp_memLp' (L.toContinuousLinearMap.comp_memLp' hp)
    have hq : MemLp (fun t => halfTrace D (z t)) 2 (timeMeasure a b) :=
      hz.of_le ((halfTrace D).continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
        (ae_of_all _ fun t => trace_norm_le D (z t))
    refine ⟨_,hq,?_⟩
    filter_upwards [hv.2.2,hg] with t ht h
    have he : (z t).val = WithLp.toLp 2 (v t,w t) :=
      Submodule.starProjection_eq_self_iff.mpr ht
    have hf : (z t).val.fst = v t := congrArg WithLp.fst he
    change onWall D (halfTrace D (z t)) = g t
    rw [onWall_halfTrace, ← Domain.hasTrace_iff_traceMap, hf]
    exact h
  · rintro ⟨q,hq,he⟩
    have hm : MemLp (fun t => (q t).val) 2 (timeMeasure a b) :=
      hq.of_le (continuous_subtype_val.comp_aestronglyMeasurable hq.aestronglyMeasurable) (ae_of_all _ fun _ => le_rfl)
    refine ⟨((D.traceMap ℝ).comp_memLp' hm).ae_eq he, _, _, Domain.graph_timeH1 hm, ?_⟩
    filter_upwards [he] with t ht
    rw [← ht]
    exact Domain.hasTrace_traceMap (q t).val


/-- On solenoidal velocities, this action is the weak normal trace in
the dual of the Hilbert trace space. Only L² regularity is used for u. -/
def normalDual : D.Velocity →L[ℝ] (Half D →L[ℝ] ℝ) :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ D.Velocity)
    (D.vectorize ∘L (WithLp.sndL 2 ℝ (D.Bulk ℝ) (D.Derivs ℝ)) ∘L
      (D.gradientGraph ℝ).subtypeL ∘L (Half D).subtypeL)

/-- A solenoidal velocity annihilates gradients of all H¹₀ scalars. -/
theorem zero_pair {u : D.Velocity} (hu : D.DivFree u) {z : D.gradientGraph ℝ}
    (ht : D.traceMap ℝ z = 0) : ⟪D.vectorize z.val.snd, u⟫ = 0 := by
  let S := {y : D.Jet ℝ | ⟪D.vectorize y.snd, u⟫ = 0}
  have hs : IsClosed S :=
    isClosed_eq ((D.vectorize.continuous.comp (WithLp.continuous_snd 2 (D.Bulk ℝ) _)).inner
      continuous_const) continuous_const
  have hz : D.HasTrace z.val.fst 0 := (Domain.hasTrace_iff_traceMap z).mpr ht
  have hc : z.val ∈ closure (D.compactJets ℝ) :=
    hz.compact_density (show D.HasGrad z.val.fst z.val.snd from z.property)
  change z.val ∈ S
  refine closure_minimal ?_ hs hc
  rintro y ⟨f,hf,hf',hsub⟩
  have hm : D.vectorize y.snd ∈ D.testGradients D.carrier :=
    ⟨f,hf.1,hf',hsub,smoothGradient D hf⟩
  exact (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span hm)

/-- Green's formula with arbitrary H¹ lifts, independently of their choice. -/
theorem normalDual_pair {u : D.Velocity} (hu : D.DivFree u) (z : D.gradientGraph ℝ) :
    normalDual D u (halfTrace D z) = ⟪D.vectorize z.val.snd, u⟫ := by
  let w := (halfTrace D z).val
  have hw : D.traceMap ℝ (z-w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (onWall_halfTrace D z).symm
  have hp := zero_pair D hu hw
  change ⟪D.vectorize (z.val.snd-w.val.snd),u⟫ = 0 at hp
  rw [map_sub,inner_sub_left,sub_eq_zero] at hp
  change ⟪u, D.vectorize w.val.snd⟫ = _
  rw [real_inner_comm, hp]

/-- Exact agreement with the weak-normal definition of H in the paper. -/
theorem hByNormal (u : D.Velocity) :
    u ∈ D.H ↔ D.DivFree u ∧ normalDual D u = 0 := by
  constructor
  · intro hu
    refine ⟨D.divFree_of_mem_H hu, ?_⟩
    apply ContinuousLinearMap.ext
    intro q
    change ⟪u, D.vectorize q.val.val.snd⟫ = 0
    rw [real_inner_comm]
    exact (hBySobolev D u).mp hu q.val.val.fst _ q.val.property
  · rintro ⟨hu,h⟩
    apply (hBySobolev D u).mpr
    intro v g hg
    let z : D.gradientGraph ℝ := ⟨WithLp.toLp 2 (v,g),hg⟩
    have hp := normalDual_pair D hu z
    rw [h, zero_apply] at hp
    exact hp.symm


/-- At H¹ regularity the dual action and the ordinary trace agree.
The factor is the convention for unnormalized surface measure. -/
theorem normalDual_classical {u : D.Velocity} {h : D.Wall (Point d)}
    (hu : D.DivFree u) (ht : D.HasTrace u h) (q : Half D) :
    ⟪onWall D q, D.componentWall h⟫ = (Area.surfaceScale d : ℝ) * normalDual D u q := by
  let S := {p : D.Jet ℝ × D.Wall ℝ |
    ⟪p.2, D.componentWall h⟫ = (Area.surfaceScale d : ℝ) * ⟪D.vectorize p.1.snd, u⟫}
  have hs : IsClosed S := isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_const.mul
      ((D.vectorize.continuous.comp ((WithLp.continuous_snd 2 (D.Bulk ℝ) _).comp
        continuous_fst)).inner continuous_const))
  change ⟪onWall D q, D.componentWall h⟫ = (Area.surfaceScale d : ℝ) * ⟪u,D.vectorize q.val.val.snd⟫
  rw [real_inner_comm _ u]
  change (q.val.val, onWall D q) ∈ S
  have hh := (Domain.mem_traceClosure_iff (z := q.val.val) (h := onWall D q)).mpr
    ⟨q.val.property, Domain.hasTrace_traceMap q.val⟩
  refine closure_minimal ?_ hs hh
  rintro p ⟨f,hf,hb⟩
  change ⟪p.2, D.componentWall h⟫ = (Area.surfaceScale d : ℝ) * ⟪D.vectorize p.1.snd, u⟫
  rw [L2.inner_def,L2.inner_def]
  refine (integral_congr_ae ?_).trans ((ht.green_divFree hf.1 hu).trans ?_)
  · filter_upwards [hb, D.componentWall_ae h] with x hx hh'
    rw [hx,hh',Real.inner_apply,real_inner_comm _ (h x),mul_comm]
  · congr 1
    apply integral_congr_ae
    filter_upwards [smoothGradient D hf] with x hx
    rw [hx]

end NavierStokes.Review
