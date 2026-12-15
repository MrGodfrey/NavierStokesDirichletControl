module

public import NavierStokes.Observability.HeatPhase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Potential and multiplier derivatives in the weighted estimate

The four identities below isolate scalar coefficients involving η,
its first three spatial derivatives, and the first two time derivatives
of the factor q.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {η : Point d → ℝ} {l t : ℝ}

/-- Unscaled spatial numerator of the exponent. -/
def numerator (L u : ℝ) := Real.exp (10 * L) - β L u

theorem phase_time (hη : ContDiff ℝ ∞ η) (L s : ℝ) (ht : t ∈ Ioo 0 l) (x : Point d) :
    dt (phase η L s l) t x = q₁ s l t * numerator L (η x) :=
  ((phase_regular hη L s l).time ht x).unique
    ((q_deriv s ht).mul_const (numerator L (η x)))

theorem weight_time (η : Point d → ℝ) (L s : ℝ) (ht : t ∈ Ioo 0 l) (x : Point d) :
    HasDerivAt (fun v => weight η L s l v x) (q₁ s l t * β L (η x)) t :=
  (q_deriv s ht).mul_const _

theorem potential_eq (hη : ContDiff ℝ ∞ η) (L s : ℝ) (ht : t ∈ Ioo 0 l) (x : Point d) :
    potential (phase η L s l) t x = q₁ s l t * numerator L (η x) -
      L^2 * weight η L s l t x ^ 2 * dot η η x := by
  unfold potential dot
  rw [phase_time hη L s ht,phase_grad hη,real_inner_smul_left,real_inner_smul_right]
  ring

theorem potential_time (hη : ContDiff ℝ ∞ η) (L s : ℝ) (ht : t ∈ Ioo 0 l) (x : Point d) :
    dt (potential (phase η L s l)) t x = q₂ s l t * numerator L (η x) -
      2 * L^2 * weight η L s l t x * (q₁ s l t * β L (η x)) * dot η η x := by
  have hV := (phase_regular hη L s l).potential.time ht x
  have hd := ((q₁_deriv s ht).mul_const (numerator L (η x))).sub
    ((((weight_time η L s ht x).pow 2).const_mul (L^2)).mul_const (dot η η x))
  have he : (fun v => potential (phase η L s l) v x) =ᶠ[𝓝 t] fun v =>
      q₁ s l v * numerator L (η x) - L^2 * weight η L s l v x ^ 2 * dot η η x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv using potential_eq hη L s hv x
  rw [hV.unique (hd.congr_of_eventuallyEq he)]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem potential_dot (hη : ContDiff ℝ ∞ η) (L s : ℝ) (ht : t ∈ Ioo 0 l) (x : Point d) :
    dot (potential (phase η L s l) t) (phase η L s l t) x =
      L^2 * weight η L s l t x * q₁ s l t * β L (η x) * dot η η x +
      L^3 * weight η L s l t x ^ 3 * (2*L*(dot η η x)^2 + dot (dot η η) η x) := by
  have he : potential (phase η L s l) t = fun y =>
      q₁ s l t * numerator L (η y) - L^2 * weight η L s l t y ^ 2 * dot η η y :=
    funext (potential_eq hη L s ht)
  have hn : fderiv ℝ (fun z => numerator L (η z)) x =
      -(L * β L (η x)) • fderiv ℝ η x := by
    have h : phase η L 1 2 1 = fun z => numerator L (η z) := by
      funext z
      norm_num [phase,A,q,numerator]
    rw [← h,phase_deriv hη]
    norm_num [weight,X,q]
  have hN : DifferentiableAt ℝ (fun z => numerator L (η z)) x :=
    (differentiableAt_const _).fun_sub ((β_smooth hη L).differentiable (by simp) x)
  have hX := ((weight_regular hη L s l).slice ht).differentiable (by simp) x
  have hd := (dot_smooth hη hη).differentiable (by simp) x
  rw [show dot (potential (phase η L s l) t) (phase η L s l t) x =
    fderiv ℝ (potential (phase η L s l) t) x (gradient (phase η L s l t) x)
    from inner_gradient_left .., he,phase_grad hη]
  rw [fderiv_fun_sub (hN.const_mul _) (((hX.fun_pow 2).const_mul _).fun_mul hd),
    fderiv_const_mul hN,hn,fderiv_fun_mul ((hX.fun_pow 2).const_mul _) hd,
    fderiv_const_mul (hX.fun_pow 2),fderiv_fun_pow 2 hX,weight_deriv hη]
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul,map_smul,nsmul_eq_mul,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,dot,inner_gradient_left]
  ring

theorem lap_mul {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Point d) :
    lap (fun z => f z * g z) x = f x * lap g x + g x * lap f x + 2 * dot f g x := by
  have he : gradient (fun z => f z * g z) =
      (fun z => f z • gradient g z) + (fun z => g z • gradient f z) := by
    funext z
    apply ext_inner_right ℝ
    intro u
    rw [inner_gradient_left,fderiv_fun_mul (hf.differentiable (by simp) z)
      (hg.differentiable (by simp) z),Pi.add_apply,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,inner_gradient_left,inner_gradient_left]
    rfl
  rw [lap,he]
  erw [div_add (hf.smul (grad_smooth hg)) (hg.smul (grad_smooth hf))]
  change div (fun z => f z • gradient g z) x + div (fun z => g z • gradient f z) x = _
  rw [div_smul hf (grad_smooth hg),div_smul hg (grad_smooth hf),← inner_gradient_left,
    ← inner_gradient_left,real_inner_comm (gradient f x)]
  unfold dot lap
  ring

theorem lap_const_mul {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (b : ℝ) (x : Point d) :
    lap (fun z => b * f z) x = b * lap f x := by
  have he : gradient (fun z => b * f z) = fun z => b • gradient f z := by
    funext z
    apply ext_inner_right ℝ
    intro u
    rw [inner_gradient_left,fderiv_const_mul (hf.differentiable (by simp) z),
      real_inner_smul_left,inner_gradient_left,smul_apply,smul_eq_mul]
  rw [lap,he,div_smul (f := fun _ => b) contDiff_const (grad_smooth hf),fderiv_fun_const,
    Pi.zero_apply,zero_apply,add_zero]
  rfl

theorem adjust_lap (hη : ContDiff ℝ ∞ η) (L s l t : ℝ) (x : Point d) :
    lap (adjust η L s l t) x = 2 * L^2 * weight η L s l t x *
      ((L^2 * dot η η x + L * lap η x) * dot η η x +
        2*L * dot (dot η η) η x + lap (dot η η) x) := by
  have hX : ContDiff ℝ ∞ (weight η L s l t) := contDiff_const.mul (β_smooth hη L)
  have hg := dot_smooth hη hη
  have he : adjust η L s l t = fun z => 2*L^2 * (weight η L s l t z * dot η η z) := by
    funext z
    exact mul_assoc _ _ _
  have hD : dot (weight η L s l t) (dot η η) x =
      L * weight η L s l t x * dot (dot η η) η x := by
    unfold dot
    rw [weight_grad hη,real_inner_smul_left,real_inner_comm (gradient η x)]
  rw [he,lap_const_mul (f := fun z => weight η L s l t z * dot η η z) (hX.mul hg),
    lap_mul hX hg,weight_lap hη,hD]
  ring

end NavierStokes.Observability.Heat
