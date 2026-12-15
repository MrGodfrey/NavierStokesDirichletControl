module

public import NavierStokes.Remainder.HardyDivergence
public import NavierStokes.Pressure.Convection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating an exponential boundary profile by a defining function

The multiplier 1-exp(-λF) has zero trace. Gauss' identity therefore needs
no bound on the surface measure and no change of collar coordinates. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section

namespace NavierStokes.Domain

open Observability.Heat

variable {d : ℕ} {D : Domain d} {x : Point d}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Point d → E}


namespace Defining

variable (F : D.Defining) {μ : ℝ}

def weight (μ : ℝ) (x : Point d) := Real.exp (-μ * F.f x)

def decayFlux (μ : ℝ) (x : Point d) := (1 - F.weight μ x) • gradient F.f x

theorem weight_smooth (μ : ℝ) : ContDiff ℝ ∞ (F.weight μ) :=
  (contDiff_const.mul F.smooth).exp

theorem decayFlux_smooth (μ : ℝ) : ContDiff ℝ ∞ (F.decayFlux μ) :=
  (contDiff_const.sub (F.weight_smooth μ)).smul (grad_smooth F.smooth)

theorem decayFlux_integral [NeZero d] (μ : ℝ) :
    (∫ x, Observability.Heat.div (F.decayFlux μ) x ∂D.bulk) = 0 := by
  have h := div_integral D (F.decayFlux_smooth μ)
  have he : (∫ x, ⟪D.normal x,F.decayFlux μ x⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    simp [decayFlux,weight,F.wall x hx]
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')

theorem decayFlux_eq (μ : ℝ) (x : Point d) :
    Observability.Heat.div (F.decayFlux μ) x = (1 - F.weight μ x) * Observability.Heat.lap F.f x +
      μ * F.weight μ x * ‖gradient F.f x‖^2 := by
  have hd := F.smooth.differentiable (by simp) x
  have he := (F.weight_smooth μ).differentiable (by simp) x
  unfold decayFlux
  rw [div_smul (contDiff_const.sub (F.weight_smooth μ)) (grad_smooth F.smooth),
    fderiv_fun_sub (differentiableAt_const _ ) he,fderiv_fun_const,Pi.zero_apply,zero_sub]
  unfold weight Observability.Heat.lap
  rw [fderiv_exp (hd.const_mul (-μ)),fderiv_const_mul hd,neg_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,← inner_gradient_left,
    real_inner_self_eq_norm_sq]
  ring

private theorem decay_arithmetic {m r L G Q : ℝ} (hr : 0 ≤ r) (hμ : 0 < μ)
    (hl : 0 ≤ L) (hm : m ≤ G^2+r^2) (hQ : -L ≤ Q) :
    μ*m*Real.exp (-μ*r) ≤ L+r + ((1-Real.exp (-μ*r))*Q + μ*Real.exp (-μ*r)*G^2) := by
  have he := Real.exp_pos (-μ*r)
  have hu : Real.exp (-μ*r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hh : μ*r*Real.exp (-μ*r) ≤ 1 := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hμ.le he.le),
      mul_le_mul_of_nonneg_right hh hr,mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr hu),
      mul_nonneg hl he.le]


theorem integral_weight [NeZero d] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ μ : ℝ, 0 < μ → μ * (∫ x, F.weight μ x ∂D.bulk) ≤ B := by
  obtain ⟨m,_,hm,h⟩ := F.hardy_constants
  obtain ⟨A,hA⟩ := D.compact_closure.exists_bound_of_continuousOn
    (lap_smooth F.smooth).continuous.continuousOn
  obtain ⟨R,hR⟩ := D.compact_closure.exists_bound_of_continuousOn F.smooth.continuous.continuousOn
  let B := (∫ _x, (|A|+|R|) ∂D.bulk)
  have hb : 0 ≤ B := integral_nonneg (fun _ => by positivity)
  refine ⟨B/m,by positivity,fun μ hμ => (le_div_iff₀ hm).mpr ?_⟩
  have hi {g : Point d → ℝ} (hg : Continuous g) : Integrable g D.bulk :=
    (hg.continuousOn.integrableOn_compact D.compact_closure).mono_set subset_closure
  have hw := (hi (F.weight_smooth μ).continuous).const_mul (μ*m)
  have hd := hi (div_smooth (F.decayFlux_smooth μ)).continuous
  have hc : Integrable (fun _ : Point d => |A|+|R|) D.bulk := integrable_const _
  rw [mul_right_comm,← integral_const_mul]
  refine (integral_mono_ae hw (hc.add hd) ?_).trans ?_
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    have hx' := subset_closure hx
    have h₁ := neg_le_abs (Observability.Heat.lap F.f x) |>.trans
      ((hA x hx').trans (le_abs_self _))
    have h₂ := (le_abs_self _).trans ((hR x hx').trans (le_abs_self _))
    simp only [Pi.add_apply,F.decayFlux_eq]
    exact (decay_arithmetic (F.pos x hx).le hμ (abs_nonneg A) (h x hx).1
      (neg_le.mp h₁)).trans (add_le_add (add_le_add le_rfl h₂) le_rfl)
  simp only [Pi.add_apply]
  rw [integral_add hc hd,F.decayFlux_integral,add_zero]

end Defining

end NavierStokes.Domain
