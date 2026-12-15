module

public import NavierStokes.Observability.HeatCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The spatial flux identity for a conjugated heat equation

All functions are spatial slices. Here u is the conjugated unknown,
T its time derivative, a the exponent, V its zeroth-order potential and
h a freely chosen scalar multiplier. The full square estimate will use
h + Δa as an extra multiplier of the symmetric part.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {u T a V h : Point d → ℝ}

/-- Inner product of gradients. -/
def dot (f g : Point d → ℝ) (x : Point d) := ⟪gradient f x,gradient g x⟫

theorem dot_smooth {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (dot f g) := (grad_smooth hf).inner ℝ (grad_smooth hg)

theorem dot_self (u : Point d → ℝ) (x : Point d) :
    dot u u x = ‖gradient u x‖ ^ 2 := real_inner_self_eq_norm_sq _

theorem dot_deriv {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x z : Point d) :
    fderiv ℝ (dot f g) x z =
      hess f x z (gradient g x) + hess g x z (gradient f x) := by
  unfold dot hess
  rw [fderiv_inner_apply ℝ ((grad_smooth hf).differentiable (by simp) x)
    ((grad_smooth hg).differentiable (by simp) x),real_inner_comm (gradient f x),add_comm]

/-- The symmetric part. -/
def plus (u V : Point d → ℝ) (x : Point d) := -lap u x + V x * u x

/-- Time derivative, transport and the adjustable multiplication term. -/
def mult (u T a h : Point d → ℝ) (x : Point d) := T x - 2 * dot u a x + h x * u x

theorem plus_smooth (hu : ContDiff ℝ ∞ u) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (plus u V) := (lap_smooth hu).neg.add (hV.mul hu)

theorem mult_smooth (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (mult u T a h) :=
  (hT.sub (contDiff_const.mul (dot_smooth hu ha))).add (hh.mul hu)

private theorem mult_deriv (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (hh : ContDiff ℝ ∞ h) (x : Point d) :
    fderiv ℝ (mult u T a h) x (gradient u x) = dot T u x -
      2 * (hess u x (gradient a x) (gradient u x) + hess a x (gradient u x) (gradient u x)) +
      (h x * dot u u x + u x * dot h u x) := by
  have H := hu.differentiable (by simp) x
  have H' := hh.differentiable (by simp) x
  have Ht := hT.differentiable (by simp) x
  have Hd := (dot_smooth hu ha).differentiable (by simp) x
  unfold mult
  rw [fderiv_fun_add (Ht.fun_sub (Hd.const_mul 2)) (H'.fun_mul H),fderiv_fun_sub Ht (Hd.const_mul 2),
    fderiv_fun_mul H' H,fderiv_fun_mul (differentiableAt_const _) Hd,fderiv_fun_const]
  simp only [smul_zero,Pi.zero_apply,add_zero,add_apply,sub_apply,smul_apply,smul_eq_mul]
  rw [dot_deriv hu ha,hess_comm hu x (gradient u x)]
  simp only [dot,inner_gradient_left]

/-- The scalar coefficient of the flux in the ∇a direction. -/
def energy (u V : Point d → ℝ) (x : Point d) := dot u u x + V x * u x ^ 2

theorem energy_smooth (hu : ContDiff ℝ ∞ u) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (energy u V) := (dot_smooth hu hu).add (hV.mul (hu.pow 2))

private theorem energy_deriv (hu : ContDiff ℝ ∞ u) (hV : ContDiff ℝ ∞ V)
    (a : Point d → ℝ) (x : Point d) :
    fderiv ℝ (energy u V) x (gradient a x) =
      2 * hess u x (gradient a x) (gradient u x) +
      (2 * V x * u x * dot u a x + u x ^ 2 * dot V a x) := by
  have H := hu.differentiable (by simp) x
  have H' := hV.differentiable (by simp) x
  have Hd := (dot_smooth hu hu).differentiable (by simp) x
  unfold energy
  rw [fderiv_fun_add Hd (H'.fun_mul (H.fun_pow 2)),fderiv_fun_mul H' (H.fun_pow 2)]
  simp only [fderiv_fun_pow 2 H,nsmul_eq_mul,add_apply,smul_apply,smul_eq_mul]
  rw [dot_deriv hu hu]
  simp only [dot,inner_gradient_left]
  norm_num
  ring

/-- All three outward fluxes in the multiplier calculation. -/
def flux (u T a V h : Point d → ℝ) : Point d → Point d :=
  (fun x => (-2 * mult u T a h x) • gradient u x) +
  (fun x => (-2 * energy u V x) • gradient a x) +
  (fun x => (u x)^2 • gradient h x)

theorem flux_smooth (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (flux u T a V h) :=
  (((contDiff_const.mul (mult_smooth hu hT ha hh)).smul (grad_smooth hu)).add
    ((contDiff_const.mul (energy_smooth hu hV)).smul (grad_smooth ha))).add
    ((hu.pow 2).smul (grad_smooth hh))

private theorem flux_div (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h) (x : Point d) :
    div (flux u T a V h) x =
      (-2 * mult u T a h x * lap u x + -2 * fderiv ℝ (mult u T a h) x (gradient u x)) +
      (-2 * energy u V x * lap a x + -2 * fderiv ℝ (energy u V) x (gradient a x)) +
      (u x ^ 2 * lap h x + 2 * u x * dot h u x) := by
  have hM := mult_smooth hu hT ha hh
  have hE := energy_smooth hu hV
  have h₁ := (contDiff_const (c := (-2 : ℝ))).mul hM
  have h₂ := (contDiff_const (c := (-2 : ℝ))).mul hE
  have h₃ := hu.pow 2
  have hg := grad_smooth hu
  have hA := grad_smooth ha
  have hH := grad_smooth hh
  unfold flux
  erw [div_add ((h₁.smul hg).add (h₂.smul hA)) (h₃.smul hH),
    div_add (h₁.smul hg) (h₂.smul hA)]
  change div (fun y => (-2 * mult u T a h y) • gradient u y) x +
    div (fun y => (-2 * energy u V y) • gradient a y) x +
    div (fun y => u y ^ 2 • gradient h y) x = _
  rw [div_smul (f := fun y => -2 * mult u T a h y) h₁ hg,
    div_smul (f := fun y => -2 * energy u V y) h₂ hA,
    div_smul (f := fun y => u y ^ 2) h₃ hH,
    fderiv_const_mul (hM.differentiable (by simp) x),
    fderiv_const_mul (hE.differentiable (by simp) x),
    fderiv_fun_pow 2 (hu.differentiable (by simp) x)]
  simp only [smul_apply,smul_eq_mul,nsmul_eq_mul,← inner_gradient_left]
  simp [lap,dot]
  left
  rw [← inner_gradient_left,← inner_gradient_left,real_inner_comm]

/-- The bulk terms left after extracting the time derivative of the energy.
The function `J` will be ∂ₜV. -/
def bulk (u a V h J : Point d → ℝ) (x : Point d) :=
  -4 * hess a x (gradient u x) (gradient u x) +
  2 * (h x + lap a x) * dot u u x +
  (2 * dot V a x - lap h x + 2 * (h x + lap a x) * V x - J x) * u x ^ 2

/-- Time derivative of the spatial energy, written in terms of the two
prescribed time jets T and J. -/
def changeEnergy (u T V J : Point d → ℝ) (x : Point d) :=
  2 * dot T u x + J x * u x ^ 2 + 2 * V x * u x * T x

theorem flux_identity (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h)
    (J : Point d → ℝ) (x : Point d) :
    2 * plus u V x * mult u T a h x = div (flux u T a V h) x +
      changeEnergy u T V J x + bulk u a V h J x := by
  rw [flux_div hu hT ha hV hh,mult_deriv hu hT ha hh,energy_deriv hu hV]
  unfold plus mult energy changeEnergy bulk
  ring

/-- Nonnegative normal component of the flux follows from the two
homogeneous Dirichlet traces and the outward sign of the exponent. -/
theorem flux_boundary (hu : ContDiff ℝ ∞ u) (h0 : ∀ x ∈ frontier D.carrier, u x = 0)
    (hT : ∀ x ∈ frontier D.carrier, T x = 0) (a V h : Point d → ℝ)
    {x : Point d} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,flux u T a V h x⟫ =
      2 * (fderiv ℝ a x (D.normal x)) * dot u u x := by
  let c := ⟪gradient u x,D.normal x⟫
  have he : gradient u x = c • D.normal x := wall_gradient hu h0 hx
  simp only [flux,Pi.add_apply,inner_add_right,real_inner_smul_right,
    mult,energy,h0 x hx,hT x hx,dot,he,real_inner_smul_left,real_inner_self_eq_norm_sq,
    D.normal_unit hx,← inner_gradient_left,real_inner_comm (D.normal x) (gradient a x)]
  rw [norm_smul,D.normal_unit hx,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem flux_nonneg [NeZero d] (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h)
    (h0 : ∀ x ∈ frontier D.carrier, u x = 0)
    (ht : ∀ x ∈ frontier D.carrier, T x = 0)
    (hn : ∀ x ∈ frontier D.carrier, 0 ≤ fderiv ℝ a x (D.normal x)) :
    0 ≤ ∫ x, div (flux u T a V h) x ∂D.bulk := by
  apply div_nonneg D (flux_smooth hu hT ha hV hh)
  intro x hx
  rw [flux_boundary hu h0 ht a V h hx,dot_self]
  exact mul_nonneg (mul_nonneg (by norm_num) (hn x hx)) (sq_nonneg _)

end NavierStokes.Observability.Heat
