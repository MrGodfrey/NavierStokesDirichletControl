module

public import NavierStokes.Linear.SmoothingSlots
import Mathlib.Tactic.FieldSimp

/-! # Affine time pullback and amplitude changes of physical waves -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Smooth
variable {n : ℕ} {D : Domain n} {Q : Set (Point n)} {j : Fin n}
    {I J : Set ℝ} {a h : ℝ} {χ : Smooth ℝ}

structure Retimes (I J : Set ℝ) (a h : ℝ) (χ : Smooth ℝ) : Prop where
  nonzero : h ≠ 0
  maps : ∀ t ∈ tsupport χ.val, a+h*t ∈ I → t ∈ J

def pull (a h : ℝ) (χ : Smooth ℝ) (f : Smooth (SpaceTime n)) : Smooth (SpaceTime n) :=
  ⟨fun z => χ.val z.1 * f.val (slot a h z),
    ((regular χ).comp contDiff_fst).mul ((regular f).comp (slot_smooth _ _))⟩

theorem pull_ev (a h : ℝ) (χ : Smooth ℝ) (f : Smooth (SpaceTime n)) (t : ℝ) (x : Point n) :
    ev (t,x) (pull a h χ f) = χ.val t * ev (a+h*t,x) f := rfl

theorem Retimes.sq (hr : Retimes I J a h χ) : Retimes I J a h (χ^2) := by
  refine ⟨hr.nonzero,fun t ht => hr.maps t ?_⟩
  refine closure_mono (s := Function.support (χ^2).val) (t := Function.support χ.val) ?_ ht
  intro x hx he
  exact hx (by change χ.val x ^ 2 = 0; change χ.val x = 0 at he; simp [he])

theorem Retimes.inside (hr : Retimes I J a h χ) {f : Smooth (SpaceTime n)}
    (hf : Inside (I ×ˢ Q) f) : Inside (J ×ˢ Q) (pull a h χ f) := by
  have ht : tsupport (pull a h χ f).val ⊆
      Prod.fst ⁻¹' tsupport χ.val ∩ slot a h ⁻¹' tsupport f.val := by
    apply closure_minimal _ (((isClosed_tsupport _).preimage continuous_fst).inter
      ((isClosed_tsupport _).preimage (slot_smooth a h).continuous))
    intro z hz
    change χ.val z.1 * f.val (slot a h z) ≠ 0 at hz
    exact ⟨subset_tsupport χ.val (left_ne_zero_of_mul hz),
      subset_tsupport f.val (right_ne_zero_of_mul hz)⟩
  constructor
  · refine (IsCompact.image hf.1 (slot_smooth (-a/h) h⁻¹).continuous).of_isClosed_subset
      (isClosed_tsupport _) (fun z hz => ⟨slot a h z,(ht hz).2,?_⟩)
    have h₀ := hr.nonzero
    change (-a/h+h⁻¹*(a+h*z.1),z.2) = z
    rw [show -a/h+h⁻¹*(a+h*z.1) = z.1 by field_simp;ring]
  exact fun z hz =>
    ⟨hr.maps z.1 (ht hz).1 (hf.2 (ht hz).2).1,(hf.2 (ht hz).2).2⟩

theorem pull_spatial (a h : ℝ) (χ : Smooth ℝ) (f : Smooth (SpaceTime n)) (i : Fin n)
    (t : ℝ) (x : Point n) :
    ev (t,x) ((spatialAxes n).d i (pull a h χ f)) =
      χ.val t * ev (a+h*t,x) ((spatialAxes n).d i f) := by
  rw [← atTime_deriv,← atTime_deriv]
  change fderiv ℝ (χ.val t • atTime f (a+h*t)) x (axis i) = _
  rw [fderiv_const_smul ((atTime_smooth _ _).differentiable (by simp) x)]
  rfl

def Retimes.wave (hr : Retimes I J a h χ) (w : Wave D I Q j) : Wave D J Q j where
  A t := χ.val t • w.A (a+h*t)
  φ := pull a h χ w.φ
  H := pull a h χ w.H
  F i := pull a h (χ^2) (w.F i)
  potential := hr.inside w.potential
  input := hr.inside w.input
  force i := hr.sq.inside (w.force i)
  smooth := ((regular χ).comp contDiff_fst).smul (w.smooth.comp (slot_smooth a h))
  field t x := by
    change χ.val t • w.A (a+h*t) x =
      gradient (χ.val t • atTime w.φ (a+h*t)) x +
        (χ.val t * atTime w.H (a+h*t) x) • axis j
    rw [w.field,gradient,gradient,fderiv_const_smul ((atTime_smooth _ _).differentiable
      (by simp) x),map_smul,smul_add,mul_smul]
  div t := ((w.spatial (a+h*t)).smul (χ.val t)).div
  tangent t := ((w.spatial (a+h*t)).smul (χ.val t)).tangent
  normalized t := by
    change (∫ x, χ.val t * atTime w.φ (a+h*t) x ∂D.bulk) = 0
    rw [integral_const_mul,w.normalized,mul_zero]
  mean t x hx i := by
    rw [pull_ev,w.mean _ _ hx,meanForce_scale (closure_diff_at (w.spatial _).smooth hx)]
    rfl

theorem Retimes.corrected_eq_zero (hr : Retimes I J a h χ)
    {ι : Type} [Fintype ι] {W : ι → Wave D I Q j} {f g : Fin n → Smooth (SpaceTime n)}
    {p : Smooth (SpaceTime n)} {i : Fin n} (hc : corrected f W p i = 0)
    (he : g i = pull a h (χ^2) (f i)) :
    corrected g (hr.wave ∘ W) (pull a h (χ^2) p) i = 0 := by
  apply Smooth.ext
  rintro ⟨t,x⟩
  have hz := congrArg (ev (a+h*t,x)) hc
  simp only [corrected,map_add,map_sum,map_zero] at hz
  simp only [corrected,he,map_add,map_sum,map_zero,pull_spatial,Function.comp_apply,
    Retimes.wave,pull_ev,← Finset.mul_sum,← mul_add,hz,mul_zero]

end Smoothing
end NavierStokes.Linear
