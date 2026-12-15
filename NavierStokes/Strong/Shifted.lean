module

public import NavierStokes.Strong.Local
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Recovering the elliptic variable from a shifted coercive equation -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff
open ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}

variable {N : V →L[ℝ] H →L[ℝ] H}

private theorem invertible_of_coercive (P : H →L[ℝ] H)
    (h : ∀ g, (1/2 : ℝ) * ‖g‖^2 ≤ ⟪P g,g⟫) : P.IsInvertible := by
  have hc : IsCoercive ((innerSL ℝ).comp P) := by
    refine ⟨1/2,by norm_num,fun g => ?_⟩
    rw [mul_assoc,← sq]
    exact h g
  refine ⟨hc.continuousLinearEquivOfBilin,?_⟩
  ext g
  exact ext_inner_right ℝ (fun y => hc.continuousLinearEquivOfBilin_apply g y)

private theorem quadratic {M K ε x y z : ℝ} (_hx : 0 ≤ x)
    (he : M * ε ≤ 1/4) (hz : -z ≤ M * (ε * x + K * y) * x) :
    1/2 * x^2 ≤ x^2 + (M*K)^2 * y^2 + z := by
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg x),hz,sq_nonneg (M*K*y-x/2)]

def shifted (i : V →L[ℝ] H) (N : V →L[ℝ] H →L[ℝ] H) (κ : ℝ) (u : V) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H + κ • (i.comp (adjoint i)) + N u

theorem Relative.shifted_invertible (h : Relative i N) {M : ℝ} (hM : 0 ≤ M) :
    ∃ κ : ℝ, ∀ u, ‖u‖ ≤ M → (shifted i N κ u).IsInvertible := by
  let ε := 1 / (4*(M+1))
  have he : 0 < ε := by unfold ε; positivity
  have hm : M * ε ≤ 1/4 := by
    have hε : ε * (4*(M+1)) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨K,hK,hb⟩ := h ε he
  refine ⟨(M*K)^2,fun u hu => invertible_of_coercive _ fun g => ?_⟩
  have hn := (hb u g).trans (mul_le_mul_of_nonneg_right hu (by positivity))
  have hz : -⟪N u g,g⟫ ≤ M * (ε * ‖g‖ + K * ‖adjoint i g‖) * ‖g‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
  have ha : ⟪i (adjoint i g),g⟫ = ‖adjoint i g‖^2 := by
    rw [← adjoint_inner_right,real_inner_self_eq_norm_sq]
  simp only [shifted,add_apply,id_apply,smul_apply,comp_apply,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,ha]
  exact quadratic (norm_nonneg _) hm hz

end NavierStokes.Strong
