module

public import NavierStokes.Observability.HeatSquare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Time and space derivatives on open cylinders

The derivatives below are actual derivatives of the same scalar field.
Smoothness is local in time so the weights may diverge at the ends
of the open cylinder.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ}
    {F : ℝ → Point d → E} {u : ℝ → Point d → ℝ} {t : ℝ}

/-- Full space-time smoothness at every point with time in I. -/
structure Regular (I : Set ℝ) (F : ℝ → Point d → E) : Prop where
  isOpen : IsOpen I
  smooth : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)

/-- Time derivative in the open cylinder. -/
def dt (F : ℝ → Point d → E) (t : ℝ) (x : Point d) :=
  fderiv ℝ (Function.uncurry F) (t,x) (1,0)

theorem Regular.slice (h : Regular I F) (ht : t ∈ I) : ContDiff ℝ ∞ (F t) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact (h.smooth t ht x).comp x
    (contDiffAt_const (c := t) |>.prodMk (contDiffAt_id (x := x)))

theorem Regular.time (h : Regular I F) (ht : t ∈ I) (x : Point d) :
    HasDerivAt (fun r => F r x) (dt F t x) t :=
  ((h.smooth t ht x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun s => (s,x)) (l := Function.uncurry F) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem Regular.time_smooth (h : Regular I F) : Regular I (dt F) :=
  ⟨h.isOpen,fun t ht x =>
    ((h.smooth t ht x).fderiv_right (by simp)).clm_apply contDiffAt_const⟩

private theorem slice_derivative (h : Regular I F) (ht : t ∈ I) (x : Point d) :
    fderiv ℝ (F t) x = (fderiv ℝ (Function.uncurry F) (t,x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (Point d)) := by
  have hi : HasFDerivAt (fun y : Point d => (t,y)) (ContinuousLinearMap.inr ℝ ℝ (Point d)) x :=
    (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x)
  exact (((h.smooth t ht x).differentiableAt (by simp)).hasFDerivAt.comp x hi).fderiv

theorem Regular.spatial (h : Regular I F) : Regular I (fun t => fderiv ℝ (F t)) := by
  refine ⟨h.isOpen,fun t ht x => ?_⟩
  apply (((h.smooth t ht x).fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ ℝ (Point d)))).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds (h.isOpen.mem_nhds ht)] with z hz
  exact slice_derivative h hz z.2

theorem Regular.grad (h : Regular I u) : Regular I (fun t => gradient (u t)) :=
  ⟨h.isOpen,fun t ht x => (toDual ℝ (Point d)).symm.contDiff.contDiffAt.comp (t,x)
    (h.spatial.smooth t ht x)⟩

theorem Regular.grad_dt (h : Regular I u) (ht : t ∈ I) (x : Point d) :
    dt (fun t => gradient (u t)) t x = gradient (dt u t) x := by
  apply ext_inner_right ℝ
  intro v
  let G := Function.uncurry u
  let p := fun z => fderiv ℝ G z (0,v)
  have hd := ((h.smooth t ht x).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hp : HasDerivAt (fun s => p (s,x)) (fderiv ℝ p (t,x) (1,0)) t :=
    (hd.clm_apply (differentiableAt_const (0,v))).hasFDerivAt.comp_hasDerivAt
      (f := fun s => (s,x)) (l := p) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have he : (fun s => ⟪gradient (u s) x,v⟫) =ᶠ[𝓝 t] fun s => p (s,x) := by
    filter_upwards [h.isOpen.mem_nhds ht] with s hs
    rw [inner_gradient_left,slice_derivative h hs]
    rfl
  have hi := ((h.grad.time ht x).inner ℝ (hasDerivAt_const t v)).unique
    (hp.congr_of_eventuallyEq he)
  rw [inner_zero_right,zero_add] at hi
  rw [hi,inner_gradient_left,slice_derivative h.time_smooth ht,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
  change fderiv ℝ (fun z => fderiv ℝ G z (0,v)) (t,x) (1,0) =
    fderiv ℝ (fun z => fderiv ℝ G z (1,0)) (t,x) (0,v)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply] using
    ((h.smooth t ht x).isSymmSndFDerivAt (by simp)).eq (1,0) (0,v)

theorem Regular.laplacian (h : Regular I u) : Regular I (fun t => lap (u t)) := by
  refine ⟨h.isOpen,fun t ht x => ?_⟩
  change ContDiffAt ℝ ∞ (fun z : SpaceTime d =>
    ∑ i, ⟪fderiv ℝ (gradient (u z.1)) z.2 (axis i),axis i⟫) (t,x)
  exact ContDiffAt.sum fun i _ =>
    ((h.grad.spatial.smooth t ht x).clm_apply (contDiffAt_const (c := axis i))).inner ℝ
      contDiffAt_const

theorem Regular.dot {v : ℝ → Point d → ℝ} (hu : Regular I u) (hv : Regular I v) :
    Regular I (fun t => Heat.dot (u t) (v t)) :=
  ⟨hu.isOpen,fun t ht x => (hu.grad.smooth t ht x).inner ℝ (hv.grad.smooth t ht x)⟩

theorem Regular.hess_grad {v : ℝ → Point d → ℝ} (hu : Regular I u) (hv : Regular I v) :
    Regular I (fun t x => hess (u t) x (gradient (v t) x) (gradient (v t) x)) :=
  ⟨hu.isOpen,fun t ht x => ((hu.grad.spatial.smooth t ht x).clm_apply
    (hv.grad.smooth t ht x)).inner ℝ (hv.grad.smooth t ht x)⟩

theorem Regular.on_interval (h : Regular I F) {r s : ℝ} (hI : Icc r s ⊆ I) :
    ContinuousOn (Function.uncurry F) (Icc r s ×ˢ closure D.carrier) :=
  fun z hz => (h.smooth _ (hI hz.1) z.2).continuousAt.continuousWithinAt

theorem Regular.integrable (D : Domain d) (h : Regular I u) {r s : ℝ} (hI : Icc r s ⊆ I) :
    Integrable (Function.uncurry u) ((volume.restrict (Ioc r s)).prod D.bulk) := by
  rw [Domain.bulk,Measure.prod_restrict,← Measure.volume_eq_prod]
  exact ((h.on_interval hI).integrableOn_compact
    (isCompact_Icc.prod D.compact_closure)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self subset_closure)

theorem Regular.integrable_mass (D : Domain d) (h : Regular I u)
    {r s : ℝ} (hI : Icc r s ⊆ I) :
    IntegrableOn (fun t => ∫ x, u t x ∂D.bulk) (Ioc r s) :=
  (h.integrable D hI).integral_prod_left

end NavierStokes.Observability.Heat
