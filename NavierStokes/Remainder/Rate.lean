module

public import NavierStokes.Remainder.Form
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative convection below an arbitrary form threshold

An arbitrarily small relative bound fixes the coefficient of the elliptic
variable before the smoothing scale is chosen. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {P : ℝ → H →L[ℝ] H}


variable {M K J R : ℝ}

def Dominated (i : V →L[ℝ] H) (N : V →L[ℝ] H →L[ℝ] H) (R K : ℝ) : Prop :=
  ∀ v q, ‖v‖ ≤ R → ContinuousLinearMap.adjoint i q = v → ‖N v q‖ ≤ ‖q‖/4 + K*‖v‖

theorem dominated (hn : Strong.Relative i N) (hR : 0 < R) :
    ∃ K, 0 ≤ K ∧ Dominated i N R K := by
  obtain ⟨K,hK,h⟩ := hn (R⁻¹/4) (by positivity)
  refine ⟨R*K,by positivity,fun v q hv hq => ?_⟩
  have hh := h v q
  rw [hq] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq ?_)
  rw [mul_add,← mul_assoc,← mul_div_assoc,mul_inv_cancel₀ hR.ne']
  ring

private theorem rate_scalar {W G D : ℝ}
    (hd : δ^2*D ≤ (J + M*W + δ*G/4)*(δ*G) - (δ*G)^2) :
    δ^2 * (2*D) ≤ 2*J^2 + 2*M^2*W^2 := by
  linarith only [hd,sq_nonneg (J + M*W - δ*G),sq_nonneg (δ*G),sq_nonneg (J-M*W)]

theorem Dominated.rate (h : Dominated i N R K) (hδ : 0 < δ)
    {v : V} {p q l z : H}
    (hv : ‖v‖ ≤ R) (hq : ContinuousLinearMap.adjoint i q = v)
    (he : p + q = l + z - N v q)
    (hf : δ*‖l‖ ≤ J) (hb : δ*‖z‖ ≤ M*‖v‖) :
    δ^2 * (2*⟪p,q⟫) ≤ 2*J^2 + 2*(M+δ*K)^2*‖v‖^2 := by
  have hn := h v q hv hq
  have hu : δ * ‖l + z - N v q‖ ≤ J + (M+δ*K)*‖v‖ + δ*‖q‖/4 := by
    have hs := (norm_sub_le (l + z) (N v q)).trans (add_le_add (norm_add_le l z) hn)
    linarith only [mul_le_mul_of_nonneg_left hs hδ.le,hf,hb]
  rw [eq_sub_iff_add_eq.mpr he,inner_sub_left,real_inner_self_eq_norm_sq]
  apply rate_scalar (G := ‖q‖)
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ δ*‖q‖ by positivity),
    mul_le_mul_of_nonneg_left (real_inner_le_norm (l + z - N v q) q) (sq_nonneg δ)]

theorem Dominated.unscaled (h : Dominated i N R K)
    {v : V} {p q l z : H}
    (hv : ‖v‖ ≤ R) (hq : ContinuousLinearMap.adjoint i q = v)
    (he : p + q = l + z - N v q)
    (hf : ‖l‖ ≤ J) (hb : ‖z‖ ≤ M*‖v‖) :
    2*⟪p,q⟫ ≤ 2*J^2 + 2*(M+K)^2*‖v‖^2 := by
  simpa only [one_pow,one_mul] using h.rate (δ := 1) zero_lt_one hv hq he
    ((one_mul _).le.trans hf) ((one_mul _).le.trans hb)

end NavierStokes.Remainder
