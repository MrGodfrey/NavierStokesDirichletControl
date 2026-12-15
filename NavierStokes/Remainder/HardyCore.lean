module

public import NavierStokes.Remainder.HardyDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hardy's inequality on smooth compactly supported vector fields -/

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

variable {m L : ℝ}

private theorem scalar_flux {U W X G r A : ℝ}
    (hm : 0 < m) (hg : m ≤ G^2 + r^2) (he : r*X = U)
    (ha : A ≤ X*U*L - G^2 * X^2 + 2*X*(W*G)) :
    m^2 * X^2 ≤ (10*m + 4*L^2)*(U^2 + W^2) - 4*m*A := by
  have he' := congrArg (fun a => a^2) he
  have hb : 2*A ≤ 2*X*U*L - m*X^2 + U^2 + 4*W^2 := by
    linarith only [ha,sq_nonneg (X*G-2*W),mul_le_mul_of_nonneg_right hg (sq_nonneg X),he']
  linarith only [mul_le_mul_of_nonneg_left hb hm.le,sq_nonneg (m*X-2*L*U),
    show 0 ≤ 8*m*U^2 by positivity,show 0 ≤ (2*m+4*L^2)*W^2 by positivity]

variable (F : D.Defining)

theorem flux_bound (hm : 0 < m)
    (h : ∀ x ∈ D.carrier, m ≤ ‖gradient F.f x‖^2 + F.f x ^ 2 ∧ lap F.f x ≤ L)
    (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ D.carrier) (hx : x ∈ D.carrier) :
    m^2 * (F.ratio u x)^2 ≤ (10*m+4*L^2) * traceEnergy u x -
      4*m * Observability.Heat.div (F.flux u) x := by
  have hf := F.pos x hx
  have ht : 0 ≤ F.ratio u x := mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hf.le)
  apply scalar_flux hm (h _ hx).1
  · rw [ratio,mul_comm,mul_assoc,inv_mul_cancel₀ hf.ne',mul_one]
  rw [F.flux_eq hu hs hx]
  refine add_le_add (sub_le_sub ?_ le_rfl) ?_
  · exact mul_le_mul_of_nonneg_left (h _ hx).2 (by positivity)
  have he := (real_inner_le_norm (u x) (fderiv ℝ u x (gradient F.f x))).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ u x).le_opNorm _) (norm_nonneg _))
  unfold ratio
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(F.f x)⁻¹ by positivity)]

theorem ratio_integral [NeZero d] (hm : 0 < m)
    (h : ∀ x ∈ D.carrier, m ≤ ‖gradient F.f x‖^2 + F.f x ^ 2 ∧ lap F.f x ≤ L)
    {z : D.Jet E} (hr : D.Represents z u) (hs : tsupport u ⊆ D.carrier) :
    m^2 * (∫ x, (F.ratio u x)^2 ∂D.bulk) ≤ (10*m+4*L^2) * ‖z‖^2 := by
  have hi {g : Point d → ℝ} (hg : Continuous g) : Integrable g D.bulk :=
    (hg.continuousOn.integrableOn_compact D.compact_closure).mono_set subset_closure
  have hc : Integrable (fun x => (F.ratio u x)^2) D.bulk :=
    hi ((F.ratio_continuous hr.1 hs).pow 2)
  have ht := (D.traceEnergy_integrable hr.1).const_mul (10*m+4*L^2)
  have hd := (hi (div_smooth (F.flux_smooth hr.1 hs)).continuous).const_mul (4*m)
  rw [← integral_const_mul]
  refine (integral_mono_ae (hc.const_mul (m^2)) (ht.sub hd) ?_).trans ?_
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact F.flux_bound hm h hr.1 hs hx
  simp only [Pi.sub_apply]
  rw [integral_sub ht hd,integral_const_mul,integral_const_mul,F.flux_integral hr.1 hs,
    mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left hr.energy_le (by positivity)

end Defining

end NavierStokes.Domain
