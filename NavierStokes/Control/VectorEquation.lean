module

public import NavierStokes.Control.VectorField
import Mathlib.Tactic.Abel

/-!
# equations for a strong velocity in a smooth drift

The stationary Stokes load is unprojected. Equality of its continuous
representatives upgrades the almost-everywhere momentum identity to
every spatial interior point and every open-interval time.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear Pressure

variable {d : ℕ} [NeZero d] {D : Domain d} {u l : D.Path}
    {B : Background d} {a b t : ℝ} {x : Point d}
    {F : NavierStokes.Force d} {hF : ContDiff ℝ ∞ F} {v : ℝ → D.VGraph}

theorem SmoothLoad.vector_balance
    (h : SmoothLoad D B a b (bodySlice D hF.continuous) v l)
    (hu : ∀ k, SmoothOrder D k (D.massInclusion ∘ v) (Ioo a b))
    (hl : ∀ k, SmoothOrder D k l (Ioo a b))
    (ht : t ∈ Ioo a b) (hx : x ∈ D.carrier) :
    let u := D.massInclusion ∘ v
    let W := fun y => field u (t,y)
    F (t,x) - field (deriv u) (t,x) - field l (t,x) =
      fderiv ℝ W x (B.slice t x + W x) + fderiv ℝ (B.slice t) x (W x) := by
  let u := D.massInclusion ∘ v
  let W := fun y => field u (t,y)
  let A := fun y => F (t,y) - field (deriv u) (t,y) - field l (t,y)
  let C := fun y => fderiv ℝ W y (B.slice t y + W y) + fderiv ℝ (B.slice t) y (W y)
  have hd := fun k => (hu k).derivative isOpen_Ioo
  have hw : ContDiffOn ℝ ∞ W D.carrier := field_slice hu ht
  have hA : ContinuousOn A D.carrier :=
    (((hF.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn).sub
      (field_slice hd ht).continuousOn).sub (field_slice hl ht).continuousOn
  have hC : ContinuousOn C D.carrier :=
    ((hw.continuousOn_fderiv_of_isOpen D.isOpen (by simp)).clm_apply
      ((B.slice_smooth t).continuous.continuousOn.add hw.continuousOn)).add
        (((B.slice_smooth t).continuous_fderiv (by simp)).continuousOn.clm_apply hw.continuousOn)
  have he : A =ᵐ[D.bulk] C := by
    filter_upwards [field_ae hu ht,field_ae hd ht,field_ae hl ht,bodySlice_ae D hF.continuous t,
      h.equation t ht,Lp.coeFn_sub (bodySlice D hF.continuous t - deriv u t) (l t),
      Lp.coeFn_sub (bodySlice D hF.continuous t) (deriv u t),ae_all_iff.mpr (field_gradient_ae hu ht)]
      with y hw' hd' hl' hf' heq h₁ h₂ hg
    have he : W y = D.VEmbed (v t) y := hw'
    change F (t,y) - field (deriv u) (t,y) - field l (t,y) = C y
    have eq : A y = (bodySlice D hF.continuous t - deriv u t - l t) y := by
      unfold A
      rw [h₁,Pi.sub_apply,h₂,Pi.sub_apply,hf',hl',hd']
    refine eq.trans (heq.trans ?_)
    unfold C
    rw [he]
    conv_rhs => lhs; rw [← sum_axis (B.slice t y + D.VEmbed (v t) y)]
    rw [map_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,PiLp.add_apply,← hg j]
  exact Measure.eqOn_of_ae_eq (μ := volume) he hA hC
    (by rw [D.isOpen.interior_eq]; exact subset_closure) hx

theorem SmoothLoad.pointwise
    (h : SmoothLoad D B a b (bodySlice D hF.continuous) v l)
    (hu : ∀ k, SmoothOrder D k (D.massInclusion ∘ v) (Ioo a b))
    (hl : ∀ k, SmoothOrder D k l (Ioo a b))
    (ht : t ∈ Ioo a b) (hx : x ∈ D.carrier) :
    let V := Function.curry (field (D.massInclusion ∘ v))
    let p := Function.curry (pressureField D l)
    D.pointNS V p t x + fderiv ℝ (V t) x (B.slice t x) +
      fderiv ℝ (B.slice t) x (V t x) = F (t,x) := by
  let u := D.massInclusion ∘ v
  let W := fun y => field u (t,y)
  have hvel : (D.stokesSolve (l t)).1.val.fst = u t := by rw [h.velocity t ht]; rfl
  have he : F (t,x) - field (deriv u) (t,x) - field l (t,x) =
      fderiv ℝ W x (B.slice t x + W x) + fderiv ℝ (B.slice t) x (W x) :=
    h.vector_balance (hF := hF) hu hl ht hx
  rw [map_add,← field_stokes_vector hu hl ht hvel hx] at he
  change deriv (fun s => field u (s,x)) t - D.vectorLaplace W x + fderiv ℝ W x (W x) +
      gradient (fun y => pressureField D l (t,y)) x + fderiv ℝ W x (B.slice t x) +
        fderiv ℝ (B.slice t) x (W x) = F (t,x)
  rw [field_time_vector hu ht (subset_closure hx)]
  rw [← eq_sub_iff_add_eq.mp (eq_sub_iff_add_eq.mp he.symm)]
  unfold W u
  abel

end NavierStokes.Remainder
