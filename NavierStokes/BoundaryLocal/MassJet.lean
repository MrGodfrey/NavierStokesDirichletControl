module

public import NavierStokes.BoundaryLocal.InteriorField
public import NavierStokes.Linear.SmoothingPositive
public import NavierStokes.Linear.Trajectories
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive-time bounds in terms of mass, without a normalization hypothesis -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong Stokes

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b M δ : ℝ} {x : V} {d : ℝ → H} {w : ℝ → V}
    {B : ℝ → V →L[ℝ] H}

theorem Solution.regular_mass (h : Solution i B a b x 0 w d)
    (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hd : 0 < δ) (hb : a+δ ≤ b) (hl : b-a ≤ 1) (hB : BoundedDrift B a b M) :
    ∀ t ∈ Icc (a+δ) b, ‖w t‖ ≤ regularCost M δ * ‖i x‖ := by
  intro t ht
  by_cases hx : i x = 0
  · have he := hi (hx.trans (map_zero i).symm)
    subst x
    have hm := h.form_bound hc hi hB.continuous MemLp.zero hB.bound
      (t := t) ⟨by linarith [ht.1],ht.2⟩
    simpa [MemLp.toLp_zero] using hm
  have hn := norm_pos_iff.mpr hx
  have hs := h.smul ‖i x‖⁻¹
  rw [smul_zero] at hs
  have hx' : ‖i (‖i x‖⁻¹ • x)‖ = 1 := by
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hp := (hs.regular_part hc hi hd hb hl hx' hB).1 t ht
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hn,mul_comm] at hp
  exact hp

theorem regularCost_le (M : ℝ) (hd : 0 < δ) (hl : δ ≤ 1) :
    regularCost M (δ/2) ≤ (1 + (2 + M^2) * Real.exp (M^2)) * δ⁻¹ := by
  have hs : 1 ≤ δ⁻¹ := (one_le_inv₀ hd).mpr hl
  let A := ((δ/2)⁻¹ + M^2) * Real.exp (M^2)
  have ha : Real.sqrt A ≤ 1 + A := by
    have he : 0 ≤ A := by unfold A; positivity
    nlinarith [Real.sq_sqrt he,sq_nonneg A]
  refine ha.trans ?_
  unfold A
  conv_rhs => rw [add_mul,one_mul,mul_right_comm _ (Real.exp _)]
  rw [inv_div]
  refine add_le_add hs (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [add_mul,div_eq_mul_inv]
  exact add_le_add le_rfl (le_mul_of_one_le_right (sq_nonneg _) hs)

theorem JetBound.zero_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (t : ℝ) (h : 0 ≤ M) : JetBound k (0 : ℝ → E) t M := by
  induction k with
  | zero => exact zero (by simpa using h)
  | succ k ih =>
    refine succ (by simpa using h) ?_
    simpa using ih

end NavierStokes.Linear
