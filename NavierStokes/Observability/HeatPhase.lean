module

public import NavierStokes.Observability.HeatConjugate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The explicit exponent and multiplier for the heat estimate

We use h = 2λ²X|∇η|², where X is the scaled spatial exponential.
This choice avoids fourth derivatives of the spatial factor.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {η : Point d → ℝ} {L l s t : ℝ}

/-- Scaled spatial exponential sξ. -/
def weight (η : Point d → ℝ) (L s l t : ℝ) (x : Point d) :=
  X L (q s l t) (η x)

/-- Scaled Carleman exponent sα. -/
def phase (η : Point d → ℝ) (L s l t : ℝ) (x : Point d) :=
  A L (q s l t) (η x)

/-- Additional scalar part of the multiplier. -/
def adjust (η : Point d → ℝ) (L s l t : ℝ) (x : Point d) :=
  2 * L^2 * weight η L s l t x * dot η η x

theorem q_regular (s l : ℝ) : Regular (Ioo 0 l) (fun t (_ : Point d) => q s l t) := by
  refine ⟨isOpen_Ioo,fun t ht x => ?_⟩
  change ContDiffAt ℝ ∞ (fun p : SpaceTime d => s / (p.1 * (l-p.1)) ^ 4) (t,x)
  exact contDiffAt_const.div (contDiffAt_fst.mul
    (contDiffAt_const.sub contDiffAt_fst) |>.pow 4) (pow_ne_zero _ (prod_pos ht).ne')

theorem spatial_regular (hη : ContDiff ℝ ∞ η) (l : ℝ) :
    Regular (Ioo 0 l) (fun _ => η) :=
  ⟨isOpen_Ioo,fun t _ x => hη.contDiffAt.comp (t,x) contDiffAt_snd⟩

theorem β_smooth (hη : ContDiff ℝ ∞ η) (L : ℝ) :
    ContDiff ℝ ∞ (fun x => β L (η x)) :=
  (contDiff_const.mul (contDiff_const.add hη)).exp

theorem weight_regular (hη : ContDiff ℝ ∞ η) (L s l : ℝ) :
    Regular (Ioo 0 l) (weight η L s l) :=
  (q_regular s l).mul (spatial_regular (β_smooth hη L) l)

theorem phase_regular (hη : ContDiff ℝ ∞ η) (L s l : ℝ) :
    Regular (Ioo 0 l) (phase η L s l) :=
  (q_regular s l).mul ((Regular.const isOpen_Ioo (Real.exp (10*L))).sub
    (spatial_regular (β_smooth hη L) l))

theorem adjust_regular (hη : ContDiff ℝ ∞ η) (L s l : ℝ) :
    Regular (Ioo 0 l) (adjust η L s l) :=
  ((Regular.const isOpen_Ioo _).mul (weight_regular hη L s l)).mul
    (spatial_regular (dot_smooth hη hη) l)

theorem weight_deriv (hη : ContDiff ℝ ∞ η) (L s l t : ℝ) (x : Point d) :
    fderiv ℝ (weight η L s l t) x =
      (L * weight η L s l t x) • fderiv ℝ η x := by
  have he := (β_smooth hη L).differentiable (by simp) x
  have hd := hη.differentiable (by simp) x
  unfold weight X
  rw [fderiv_const_mul he]
  have hβ : fderiv ℝ (fun z => β L (η z)) x = β L (η x) • L • fderiv ℝ η x := by
    unfold β
    have h : DifferentiableAt ℝ (fun z => 8 + η z) x :=
      (differentiableAt_const _).fun_add hd
    rw [fderiv_exp (h.const_mul L),fderiv_const_mul h,
      fderiv_fun_add (differentiableAt_const _) hd,fderiv_fun_const,Pi.zero_apply,zero_add]
  rw [hβ,smul_smul,smul_smul,mul_comm _ L]

theorem phase_deriv (hη : ContDiff ℝ ∞ η) (L s l t : ℝ) (x : Point d) :
    fderiv ℝ (phase η L s l t) x =
      (-(L * weight η L s l t x)) • fderiv ℝ η x := by
  have he := (β_smooth hη L).differentiable (by simp) x
  have hi : DifferentiableAt ℝ (weight η L s l t) x := he.const_mul _
  have h : phase η L s l t = fun z =>
      q s l t * Real.exp (10*L) - weight η L s l t z := by
    funext z
    exact mul_sub _ _ _
  rw [h,fderiv_fun_sub (differentiableAt_const _) hi,fderiv_fun_const,Pi.zero_apply,
    zero_sub,weight_deriv hη,neg_smul]

theorem phase_grad (hη : ContDiff ℝ ∞ η) (L s l t : ℝ) :
    gradient (phase η L s l t) = fun x =>
      (-(L * weight η L s l t x)) • gradient η x := by
  funext x
  apply ext_inner_right ℝ
  intro z
  rw [real_inner_smul_left,inner_gradient_left,inner_gradient_left,phase_deriv hη,
    smul_apply,smul_eq_mul]

theorem weight_grad (hη : ContDiff ℝ ∞ η) (L s l t : ℝ) :
    gradient (weight η L s l t) = fun x =>
      (L * weight η L s l t x) • gradient η x := by
  funext x
  apply ext_inner_right ℝ
  intro z
  rw [real_inner_smul_left,inner_gradient_left,inner_gradient_left,weight_deriv hη,
    smul_apply,smul_eq_mul]

theorem phase_hess (hη : ContDiff ℝ ∞ η) (L s l t : ℝ) (x z : Point d) :
    hess (phase η L s l t) x z z =
      -L ^ 2 * weight η L s l t x * ⟪gradient η x,z⟫ ^ 2 -
      L * weight η L s l t x * hess η x z z := by
  have hX : DifferentiableAt ℝ (weight η L s l t) x :=
    ((β_smooth hη L).differentiable (by simp) x).const_mul _
  have hM : DifferentiableAt ℝ (fun z => -(L * weight η L s l t z)) x :=
    (hX.const_mul _).neg
  unfold hess
  rw [phase_grad hη,fderiv_fun_smul hM ((grad_smooth hη).differentiable (by simp) x),
    fderiv_fun_neg,fderiv_const_mul hX,weight_deriv hη]
  simp only [add_apply,smul_apply,neg_apply,smul_eq_mul,ContinuousLinearMap.smulRight_apply,
    inner_add_left,real_inner_smul_left,inner_gradient_left]
  ring

theorem phase_lap (hη : ContDiff ℝ ∞ η) (L s l t : ℝ) (x : Point d) :
    lap (phase η L s l t) x =
      -(L * weight η L s l t x) * (L * dot η η x + lap η x) := by
  have hX : ContDiff ℝ ∞ (weight η L s l t) := contDiff_const.mul (β_smooth hη L)
  have hM : ContDiff ℝ ∞ (fun z => -(L * weight η L s l t z)) := (contDiff_const.mul hX).neg
  rw [lap,phase_grad hη,div_smul hM (grad_smooth hη),fderiv_fun_neg,
    fderiv_const_mul (hX.differentiable (by simp) x),weight_deriv hη]
  simp only [neg_apply,smul_apply,smul_eq_mul,dot,inner_gradient_left,lap]
  ring

theorem weight_lap (hη : ContDiff ℝ ∞ η) (L s l t : ℝ) (x : Point d) :
    lap (weight η L s l t) x =
      (L * weight η L s l t x) * (L * dot η η x + lap η x) := by
  have hX : ContDiff ℝ ∞ (weight η L s l t) := contDiff_const.mul (β_smooth hη L)
  have hM : ContDiff ℝ ∞ (fun z => L * weight η L s l t z) := contDiff_const.mul hX
  rw [lap,weight_grad hη,div_smul hM (grad_smooth hη),
    fderiv_const_mul (hX.differentiable (by simp) x),weight_deriv hη]
  simp only [smul_apply,smul_eq_mul,dot,inner_gradient_left,lap]
  ring

/-- The sign of the exponent gives precisely the nonnegative boundary flux
needed in the square estimate. -/
theorem phase_normal {W : Set (Point d)} (F : D.SpatialWeight W) (hL : 8 ≤ L)
    (hs : l ^ 4 + l ^ 8 ≤ s) (ht : t ∈ Ioo 0 l) (x : Point d) (hx : x ∈ frontier D.carrier) :
    0 ≤ fderiv ℝ (phase F.f L s l t) x (D.normal x) := by
  obtain ⟨c,hc,hd⟩ := F.deriv x hx
  have hq := zero_lt_one.trans_le (one_le_q hs ht)
  have hX : 0 < weight F.f L s l t x := mul_pos hq (Real.exp_pos _)
  have hl : 0 < L := by linarith
  rw [phase_deriv F.smooth,smul_apply,smul_eq_mul,hd,real_inner_self_eq_norm_sq,
    D.normal_unit hx,one_pow,mul_one,neg_mul_neg]
  exact (mul_pos (mul_pos hl hX) hc).le

end NavierStokes.Observability.Heat
