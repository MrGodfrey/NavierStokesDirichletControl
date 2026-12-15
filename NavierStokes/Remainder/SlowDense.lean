module

public import NavierStokes.Remainder.SlowGraph
public import NavierStokes.Stokes.TransportSmooth
public import NavierStokes.Stokes.NormalDensity

/-! # Approximation in the full graph of the shifted Stokes operator -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)

private def restoreLoad : D.Velocity →L[ℝ] D.Velocity :=
  ContinuousLinearMap.id ℝ _ + D.H10Embed ∘L D.stokesVelocity ∘L D.stokesSolve

private theorem restoreLoad_shift (q : D.Velocity) :
    D.restoreLoad (q - D.VEmbed (D.VAdjoint q)) = q := by
  change q - D.VEmbed (D.VAdjoint q) +
    (D.stokesSolve (q - D.VEmbed (D.VAdjoint q))).1.val.fst = q
  rw [Strong.shifted_load]
  exact sub_add_cancel _ _

private theorem restoreLoad_adjoint (f : D.Velocity) :
    (D.VAdjoint (D.restoreLoad f)).val = (D.stokesSolve f).1.val := by
  let v : D.VGraph := ⟨(D.stokesSolve f).1.val,D.stokesSolve_mem f⟩
  suffices D.VAdjoint (D.restoreLoad f) = v from congrArg Subtype.val this
  apply ext_inner_right ℝ
  intro z
  have hz : D.divergence (D.vToDirichlet z) = 0 :=
    (D.divergence_eq_zero_iff (D.vToDirichlet z)).mpr z.property
  have he := D.stokesSolve_weak f (D.vToDirichlet z)
  rw [← D.divergence_val,hz] at he
  change ⟪v.val.snd,z.val.snd⟫ - ⟪_,(0 : D.Bulk ℝ)⟫ = ⟪f,D.VEmbed z⟫ at he
  rw [inner_zero_right,sub_zero] at he
  rw [VAdjoint,ContinuousLinearMap.adjoint_inner_left,D.VGraph_inner,he]
  change ⟪f + D.VEmbed v,D.VEmbed z⟫ = _
  rw [inner_add_left,add_comm]

private theorem restoreLoad_smooth {f : D.Velocity} {b : Fin d → Point d → ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (he : ∀ i, ⇑(D.componentBulk i f) =ᵐ[D.bulk] b i) :
    ∃ W, D.Represents (D.VAdjoint (D.restoreLoad f)).val W ∧ EqOn W 0 (frontier D.carrier) := by
  let z := (D.stokesSolve f).1
  let w (x : Point d) := WithLp.toLp 2 fun i => D.highRep (D.componentBulk i z.val.fst) x
  have hg := (D.stokesSolve_all hb he).1
  have hw : ContDiffOn ℝ ∞ w (closure D.carrier) :=
    contDiffOn_euclidean.mpr (fun i => (hg i).highRep_smoothOn.1)
  obtain ⟨W,hW,_,hw'⟩ := D.extend_closure hw
  have ha : ⇑(D.VEmbed (D.VAdjoint (D.restoreLoad f))) =ᵐ[D.bulk] W := by
    change ⇑(D.VAdjoint (D.restoreLoad f)).val.fst =ᵐ[D.bulk] W
    rw [D.restoreLoad_adjoint]
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
      ae_all_iff.mpr fun i => (hg i).highRep_smoothOn.2.trans (D.componentBulk_ae i _)]
      with x hx he'
    rw [← hw' (subset_closure hx)]
    exact PiLp.ext fun i => (he' i).symm
  refine ⟨W,represents_of_velocity hW ha,fun x hx => ?_⟩
  rw [← hw' (frontier_subset_closure hx)]
  exact PiLp.ext fun i => D.highRep_component_zero z i (hg i) hx

/-- Smooth approximants converge in the ambient load, so the associated
velocities converge in the form norm. Gradient loads are retained. -/
theorem smooth_stokes_dense (q : D.Velocity) :
    ∃ Q : ℕ → D.Velocity, Tendsto Q atTop (𝓝 q) ∧
      ∀ n, ∃ W, D.Represents (D.VAdjoint (Q n)).val W ∧ EqOn W 0 (frontier D.carrier) := by
  let f := q - D.VEmbed (D.VAdjoint q)
  obtain ⟨Z,hZ,h⟩ := D.vectorSobolev_density 0 (D.vectorSobolev0 f)
  refine ⟨D.restoreLoad ∘ D.vectorSobolevEmbed 0 ∘ Z,?_,fun n => ?_⟩
  · have ht := (((D.restoreLoad.continuous.comp (D.vectorSobolevEmbed 0).continuous).tendsto
      _).comp hZ)
    rw [Function.comp_apply,D.vectorSobolev0_apply,D.restoreLoad_shift] at ht
    exact ht
  · choose b hb he using h n
    exact D.restoreLoad_smooth hb he

end NavierStokes.Domain
