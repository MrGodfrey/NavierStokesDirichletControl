module

public import NavierStokes.Observability.HeatTime
public import NavierStokes.Observability.Weights
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Conjugating the heat equation by a genuine exponential weight

The forward sign corresponds to the time-reversed adjoint. Both
the potential and time derivative of the conjugated unknown are
computed from the two given smooth families on the open cylinder.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {I : Set ℝ} {r s t : ℝ} {y a h : ℝ → Point d → ℝ}

/-- Change of unknown u = exp(−a)y. -/
def conjugate (a y : ℝ → Point d → ℝ) (t : ℝ) (x : Point d) :=
  Real.exp (-a t x) * y t x

/-- Zeroth-order potential from the conjugation. -/
def potential (a : ℝ → Point d → ℝ) (t : ℝ) (x : Point d) :=
  dt a t x - dot (a t) (a t) x

theorem Regular.exp (ha : Regular I a) : Regular I (fun t x => Real.exp (a t x)) :=
  ⟨ha.isOpen,fun t ht x => (ha.smooth t ht x).exp⟩

theorem Regular.conjugate (ha : Regular I a) (hy : Regular I y) :
    Regular I (Heat.conjugate a y) :=
  ha.neg.exp.mul hy

theorem Regular.potential (ha : Regular I a) : Regular I (Heat.potential a) :=
  ha.time_smooth.sub (ha.dot ha)

theorem conjugate_time (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I) (x : Point d) :
    dt (conjugate a y) t x = Real.exp (-a t x) * dt y t x -
      conjugate a y t x * dt a t x := by
  have hd := ((ha.conjugate hy).time ht x).unique (((ha.time ht x).neg.exp).mul (hy.time ht x))
  rw [hd]
  simp only [conjugate,Pi.neg_apply]
  ring

theorem conjugate_gradient (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I) :
    gradient (conjugate a y t) =
      (fun x => Real.exp (-a t x) • gradient (y t) x) +
      (fun x => -conjugate a y t x • gradient (a t) x) := by
  funext x
  apply ext_inner_right ℝ
  intro z
  have hA := (ha.slice ht).differentiable (by simp) x
  have hE : DifferentiableAt ℝ (fun z => Real.exp (-a t z)) x := hA.neg.exp
  rw [Pi.add_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_gradient_left,inner_gradient_left,inner_gradient_left]
  unfold conjugate
  rw [fderiv_fun_mul hE ((hy.slice ht).differentiable (by simp) x),
    fderiv_exp (f := fun z => -a t z) hA.neg,fderiv_fun_neg]
  simp only [add_apply,smul_apply,neg_apply,smul_eq_mul]
  ring

theorem conjugate_dot (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I) (x : Point d) :
    dot (conjugate a y t) (a t) x =
      Real.exp (-a t x) * dot (y t) (a t) x - conjugate a y t x * dot (a t) (a t) x := by
  unfold dot
  rw [conjugate_gradient ha hy ht,Pi.add_apply,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,neg_mul,sub_eq_add_neg]

theorem conjugate_lap (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I) (x : Point d) :
    lap (conjugate a y t) x =
      (Real.exp (-a t x) * lap (y t) x - Real.exp (-a t x) * dot (y t) (a t) x) -
      (conjugate a y t x * lap (a t) x + dot (conjugate a y t) (a t) x) := by
  have hE : ContDiff ℝ ∞ (fun x => Real.exp (-a t x)) := (ha.slice ht).neg.exp
  have hU : ContDiff ℝ ∞ (fun x => -conjugate a y t x) := ((ha.conjugate hy).slice ht).neg
  have hY := grad_smooth (hy.slice ht)
  have hA := grad_smooth (ha.slice ht)
  rw [lap,conjugate_gradient ha hy ht]
  erw [div_add (hE.smul hY) (hU.smul hA)]
  change div (fun z => Real.exp (-a t z) • gradient (y t) z) x +
    div (fun z => -conjugate a y t z • gradient (a t) z) x = _
  rw [div_smul hE hY,div_smul hU hA,
    fderiv_exp (f := fun z => -a t z) ((ha.slice ht).differentiable (by simp) x).neg,
    fderiv_fun_neg,fderiv_fun_neg,smul_apply,neg_apply,neg_apply,smul_eq_mul,
    ← inner_gradient_left,← inner_gradient_left,real_inner_comm (gradient (y t) x)]
  unfold dot lap
  ring

theorem conjugate_op (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I) (x : Point d) :
    op (conjugate a y t) (dt (conjugate a y) t) (a t) (potential a t) x =
      Real.exp (-a t x) * (dt y t x - lap (y t) x) := by
  unfold op plus minus potential
  rw [conjugate_time ha hy ht,conjugate_lap ha hy ht,conjugate_dot ha hy ht]
  ring

/-- The square on the right now contains the original forward heat residual. -/
theorem weighted_heat [NeZero d] (ha : Regular I a) (hy : Regular I y) (hh : Regular I h)
    (hrs : r ≤ s) (hI : Icc r s ⊆ I)
    (hz : ∀ t ∈ I, ∀ x ∈ frontier D.carrier, y t x = 0)
    (hn : ∀ t ∈ I, ∀ x ∈ frontier D.carrier, 0 ≤ fderiv ℝ (a t) x (D.normal x)) :
    let u := conjugate a y
    let V := potential a
    (∫ t in Ioc r s, ∫ x, gain (u t) (dt u t) (a t) (V t) (h t) (dt V t) x ∂D.bulk) +
      ((∫ x, energy (u s) (V s) x ∂D.bulk) - ∫ x, energy (u r) (V r) x ∂D.bulk) ≤
      ∫ t in Ioc r s, ∫ x, Real.exp (-2 * a t x) * (dt y t x - lap (y t) x)^2 ∂D.bulk := by
  have h0 (t) (ht : t ∈ I) (x) (hx : x ∈ frontier D.carrier) :
      conjugate a y t x = 0 := mul_eq_zero_of_right _ (hz t ht x hx)
  refine (gain_spacetime (ha.conjugate hy) ha ha.potential hh hrs hI h0 hn).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [conjugate_op ha hy (hI (Ioc_subset_Icc_self ht)),mul_pow,sq (Real.exp _),← Real.exp_add,
    show -a t x + -a t x = -2 * a t x by ring]

end NavierStokes.Observability.Heat
