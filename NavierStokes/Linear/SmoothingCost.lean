module

public import NavierStokes.Linear.Smoothing
public import NavierStokes.Linear.SupportWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform exponential cost for the two smoothing errors -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {a h C M K : ℝ}

theorem regular_cost (hh : h ∈ Ioc 0 1) :
    regularCost M (h/12) ≤ ((12+M^2)*Real.exp (M^2)+1)*(h^4)⁻¹ := by
  have hp := hh.1
  have h4 : h^4 ≤ h := pow_le_of_le_one hp.le hh.2 (by decide)
  have hi : h⁻¹ ≤ (h^4)⁻¹ := (inv_le_inv₀ hp (pow_pos hp _)).mpr h4
  have hu : 1 ≤ (h^4)⁻¹ := (one_le_inv₀ (pow_pos hp _)).mpr (h4.trans hh.2)
  have hm := mul_le_mul_of_nonneg_left hu (sq_nonneg M)
  have he : (h/12)⁻¹ + M^2 ≤ (12+M^2)*(h^4)⁻¹ := by
    rw [inv_div,div_eq_mul_inv]
    linarith only [hi,hm]
  let X := ((h/12)⁻¹+M^2) * Real.exp (M^2)
  have hn : 0 ≤ X := by unfold X; positivity
  have hs : Real.sqrt X ≤ X + 1 := by
    nlinarith only [Real.sq_sqrt hn,sq_nonneg (Real.sqrt X-1)]
  refine hs.trans ?_
  unfold X
  linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (M^2)).le,hu]

def factor (K M : ℝ) : ℝ :=
  4 * Real.exp (2*K^2) + 2 * ((12+M^2)*Real.exp (M^2)+1) + 1

theorem factor_one (K M : ℝ) : 1 ≤ factor K M := le_add_of_nonneg_left (by positivity)

theorem cost_bound (hh : h ∈ Ioc 0 1) :
    let E := Real.exp (factor K M * (h^4)⁻¹)
    1 ≤ E ∧ 4 * weight a K (a+h) ≤ E ∧ 2 * regularCost M (h/12) ≤ E := by
  have hp := hh.1
  have hu : 1 ≤ (h^4)⁻¹ := (one_le_inv₀ (pow_pos hp _)).mpr (pow_le_one₀ hp.le hh.2)
  have hf := factor_one K M
  have hl := mul_le_mul_of_nonneg_left hu (zero_le_one.trans hf)
  have he := Real.add_one_le_exp (factor K M * (h^4)⁻¹)
  have hw : weight a K (a+h) ≤ Real.exp (2*K^2) := by
    rw [weight,add_sub_cancel_left,Real.exp_le_exp]
    exact mul_le_of_le_one_right (by positivity) hh.2
  have hr := regular_cost (M := M) hh
  have hd : 2 * ((12+M^2)*Real.exp (M^2)+1) ≤ factor K M := by
    unfold factor
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right zero_le_one)
  have hb : 4 * Real.exp (2*K^2) ≤ factor K M := by
    unfold factor
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right zero_le_one)
  refine ⟨by linarith only [hf,hl,he],by linarith only [hl,he,hw,hb],?_⟩
  linarith only [hr,he,mul_le_mul_of_nonneg_right hd (zero_le_one.trans hu)]

end Smoothing
end NavierStokes.Linear
