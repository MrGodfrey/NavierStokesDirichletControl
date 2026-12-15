module

public import NavierStokes.Remainder.SlowLoad
public import NavierStokes.Stokes.NormalEquation
public import NavierStokes.Potential.MotionHarmonic
import Mathlib.Tactic.Abel

/-!
# Spatial and temporal vector derivatives of high-order representatives

At interior points the partial derivatives on the closed domain are
ordinary ambient partial derivatives. Vectorization preserves the
time derivative, the Laplacian and the divergence.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear Pressure

variable {d : ℕ} [NeZero d] {D : Domain d} {u l : D.Path}
    {B : Background d} {a b t : ℝ} {x : Point d}
    {F : NavierStokes.Force d} {hF : ContDiff ℝ ∞ F} {v : ℝ → D.VGraph}

theorem field_time_vector (hu : ∀ k, SmoothOrder D k u (Ioo a b))
    (ht : t ∈ Ioo a b) (hx : x ∈ closure D.carrier) :
    deriv (fun s => field u (s,x)) t = field (deriv u) (t,x) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ))
  have h : HasDerivAt (fun s => e (field u (s,x))) (e (field (deriv u) (t,x))) t :=
    hasDerivAt_pi.mpr (field_time isOpen_Ioo hu ht hx)
  have he := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  simpa only [ContinuousLinearEquiv.coe_coe,Function.comp_def,
    ContinuousLinearEquiv.symm_apply_apply] using he.deriv

theorem field_slice (hu : ∀ k, SmoothOrder D k u (Ioo a b)) (ht : t ∈ Ioo a b) :
    ContDiffOn ℝ ∞ (fun y => field u (t,y)) D.carrier :=
  (field_smooth isOpen_Ioo hu).comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hy => ⟨ht,subset_closure hy⟩)

omit [NeZero d] in
theorem vector_partial {W : Point d → Point d} (hw : ContDiffOn ℝ ∞ W D.carrier)
    (hx : x ∈ D.carrier) (i j : Fin d) :
    partialOn D j (fun y => W y i) x = fderiv ℝ W x (axis j) i := by
  have hd := (hw.contDiffAt (D.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [partialOn,fderivWithin_of_mem_nhds
    (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure),axis_component_deriv hd]
  simp [axis,EuclideanSpace.inner_single_right]

omit [NeZero d] in
theorem vector_partial_twice {W : Point d → Point d} (hw : ContDiffOn ℝ ∞ W D.carrier)
    (hx : x ∈ D.carrier) (i j : Fin d) :
    partialOn D j (partialOn D j (fun y => W y i)) x =
      fderiv ℝ (fun y => fderiv ℝ W y (axis j)) x (axis j) i := by
  have hd := (hw.fderiv_of_isOpen D.isOpen (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := axis j))
  have he : partialOn D j (fun y => W y i) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ W y (axis j) i) :=
    eventually_of_mem (D.isOpen.mem_nhds hx) fun _ hy => vector_partial hw hy i j
  rw [← vector_partial hd hx i j]
  simp only [partialOn,fderivWithin_of_mem_nhds
    (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)] at *
  exact DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _

theorem field_stokes_vector (hu : ∀ k, SmoothOrder D k u (Ioo a b))
    (hl : ∀ k, SmoothOrder D k l (Ioo a b))
    (ht : t ∈ Ioo a b) (hv : (D.stokesSolve (l t)).1.val.fst = u t)
    (hx : x ∈ D.carrier) :
    gradient (fun y => pressureField D l (t,y)) x -
      D.vectorLaplace (fun y => field u (t,y)) x = field l (t,x) := by
  apply PiLp.ext
  intro i
  rw [PiLp.sub_apply,D.vectorLaplace_eq _ hx]
  have hp : gradient (fun y => pressureField D l (t,y)) x i =
      partialOn D i (fun y => pressureField D l (t,y)) x := by
    rw [partialOn,fderivWithin_of_mem_nhds
      (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure),← inner_gradient_left]
    simp [-inner_gradient_left,axis,EuclideanSpace.inner_single_right]
  rw [hp,← field_stokes hu hl ht hv i (subset_closure hx)]
  congr 1
  change EuclideanSpace.proj (𝕜 := ℝ) i _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (vector_partial_twice (field_slice hu ht) hx i j).symm

theorem field_solenoidal (hu : ∀ k, SmoothOrder D k (D.massInclusion ∘ v) (Ioo a b))
    (ht : t ∈ Ioo a b) (hx : x ∈ D.carrier) :
    Piola.div (fun y => field (D.massInclusion ∘ v) (t,y)) x = 0 := by
  have hv := (D.divergence_eq_zero_iff (D.vToDirichlet (v t))).mpr (v t).property
  rw [Piola.div,Piola.tr_eq_sum]
  refine Eq.trans ?_ (field_div hu ht rfl hv (subset_closure hx))
  exact Finset.sum_congr rfl fun i _ => (vector_partial (field_slice hu ht) hx i i).symm

theorem field_gradient_ae (hu : ∀ k, SmoothOrder D k (D.massInclusion ∘ v) (Ioo a b))
    (ht : t ∈ Ioo a b) (j : Fin d) :
    ∀ᵐ x ∂D.bulk, fderiv ℝ (fun y => field (D.massInclusion ∘ v) (t,y)) x (axis j) =
      (v t).val.snd j x := by
  have hv : (D.vToDirichlet (v t)).val.fst = (D.massInclusion ∘ v) t := rfl
  have he (i : Fin d) := (field_space_rep hu ht hv i j).highRep_smoothOn.2.trans
    (D.componentBulk_ae i _)
  filter_upwards [ae_all_iff.mpr he,ae_restrict_mem D.isOpen.measurableSet] with y hy hm
  apply PiLp.ext
  intro i
  rw [← vector_partial (field_slice hu ht) hm i j,field_space hu ht hv i j (subset_closure hm)]
  exact hy i

end NavierStokes.Remainder
