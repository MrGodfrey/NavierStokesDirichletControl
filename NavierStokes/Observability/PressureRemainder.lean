module

public import NavierStokes.Observability.PressureTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-!
# Second-order pressure remainder controlled by the H³ norm

Bound products in the rotated wall remainder by uniform spatial
coefficients and the first two derivative traces of the pressure.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable [NeZero d] {p η : Point d → ℝ}
    {E : Type*} [NormedAddCommGroup E] {K C : ℝ}

/-- The squared L² norm of a continuous representative on the wall. -/
def wallSq (D : Domain d) (f : Point d → E) := ∫ x, ‖f x‖^2 ∂D.surface

private theorem wallSq_add {f g : Point d → E} (hf : Continuous f) (hg : Continuous g)
    (h₁ : wallSq D f ≤ C) (h₂ : wallSq D g ≤ C) :
    wallSq D (fun x => f x + g x) ≤ 4*C := by
  have hi : Integrable (fun x => ‖f x‖^2) D.surface := integrable_wall D (hf.norm.pow 2)
  have hj : Integrable (fun x => ‖g x‖^2) D.surface := integrable_wall D (hg.norm.pow 2)
  have hk : Integrable (fun x => ‖f x + g x‖^2) D.surface :=
    integrable_wall D ((hf.add hg).norm.pow 2)
  have he : wallSq D (fun x => f x + g x) ≤ 2*(wallSq D f + wallSq D g) := by
    rw [wallSq,wallSq,wallSq,← integral_add hi hj,← integral_const_mul]
    refine integral_mono hk ((hi.add hj).const_mul 2) ?_
    intro x
    dsimp only
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2).trans
      (by linarith only [sq_nonneg (‖f x‖ - ‖g x‖)])
  linarith only [he,h₁,h₂]

private theorem wallSq_sum {f : Fin d → Point d → E} (hf : ∀ i, Continuous (f i))
    (h : ∀ i, wallSq D (f i) ≤ C) :
    wallSq D (fun x => ∑ i, f i x) ≤ (d:ℝ)^2 * C := by
  have hi (i) : Integrable (fun x => ‖f i x‖^2) D.surface :=
    integrable_wall D ((hf i).norm.pow 2)
  have hj : Integrable (fun x => ‖∑ i, f i x‖^2) D.surface :=
    integrable_wall D ((continuous_finsetSum _ (fun i _ => hf i)).norm.pow 2)
  have he : wallSq D (fun x => ∑ i, f i x) ≤ (d:ℝ) * ∑ i, wallSq D (f i) := by
    unfold wallSq
    rw [← integral_finsetSum _ (fun i _ => hi i),← integral_const_mul]
    refine integral_mono hj ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) ?_
    intro x
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1:ℝ))
      (fun i => ‖f i x‖)
  refine he.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i)
    (by positivity : (0:ℝ) ≤ d)).trans_eq ?_)
  simp [sq,mul_assoc]

private theorem wallSq_mul {a b : Point d → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hK : ∀ x ∈ frontier D.carrier, ‖a x‖ ≤ K) (h : wallSq D b ≤ C) :
    wallSq D (fun x => a x * b x) ≤ K^2 * C := by
  have hi : Integrable (fun x => ‖b x‖^2) D.surface := integrable_wall D (hb.norm.pow 2)
  have hj : Integrable (fun x => ‖a x * b x‖^2) D.surface :=
    integrable_wall D ((ha.mul hb).norm.pow 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [wallSq,wallSq,← integral_const_mul]
  refine integral_mono_ae hj (hi.const_mul _) (D.ae_boundary.mono fun x hx => ?_)
  simp only [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hK x hx) 2)
    (sq_nonneg _)

private theorem wallSq_rotation (hp : ContDiff ℝ ∞ p) (i j : Fin d)
    (h : ∀ l, wallSq D (dir l p) ≤ C) :
    wallSq D (rotation i j p) ≤ 4 * C := by
  have hi : Continuous (fun x => dir j p x • axis i) :=
    (dir_smooth hp j).continuous.smul continuous_const
  have hj : Continuous (fun x => -dir i p x • axis j) :=
    (dir_smooth hp i).continuous.neg.smul continuous_const
  apply wallSq_add hi hj
  · simpa only [wallSq,norm_smul,Domain.axis_norm,mul_one] using h j
  · simpa only [wallSq,norm_smul,norm_neg,Domain.axis_norm,mul_one] using h i

omit [NeZero d] in
private theorem coefficients (D : Domain d) (hη : ContDiff ℝ ∞ η) :
    ∃ K : ℝ, ∀ i j : Fin d, ∀ x ∈ frontier D.carrier,
      ‖dir i η x‖ ≤ K ∧ ‖dir j (dir i η) x‖ ≤ K := by
  have hc := (hη.continuous_fderiv (by simp)).norm.add
    ((hη.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).norm
  obtain ⟨K,hK⟩ := D.compact_boundary.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K,fun i j x hx => ?_⟩
  have h := (le_abs_self _).trans (hK x hx)
  have hi := (fderiv ℝ η x).le_opNorm (axis i)
  have hj := (fderiv ℝ (fderiv ℝ η) x).le_opNorm (axis j)
  have hk := (fderiv ℝ (fderiv ℝ η) x (axis j)).le_opNorm (axis i)
  rw [Domain.axis_norm,mul_one] at hi hj hk
  refine ⟨hi.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans h),?_⟩
  unfold dir
  rw [fderiv_clm_apply ((hη.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) x) (differentiableAt_const _),fderiv_fun_const]
  simpa using hk.trans (hj.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans h))

theorem wallError_le (D : Domain d) (hη : ContDiff ℝ ∞ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : D.sobolev 3} {p : Point d → ℝ}, ContDiff ℝ ∞ p →
      ⇑(D.sobolevEmbed 3 z) =ᵐ[D.bulk] p → wallError D η p ≤ C * ‖z‖^2 := by
  obtain ⟨K,hK⟩ := coefficients D hη
  obtain ⟨C,hC,h⟩ := sobolev_trace_derivatives D
  have hs : (0:ℝ) < Area.surfaceScale d := NNReal.coe_pos.mpr (Area.surfaceScale_pos d)
  refine ⟨(d:ℝ)^2 * (d:ℝ)^2 * 4 * 4 * K^2 * C / Area.surfaceScale d,by positivity,?_⟩
  intro z p hp hz
  let Q := fun i j x => dir i η x * dir j p x
  have hQ (i j) : ContDiff ℝ ∞ (Q i j) :=
    (dir_smooth hη i).mul (dir_smooth hp j)
  have hd (i j l) : wallSq D (dir l (Q i j)) ≤ 4 * (K^2 * (C * ‖z‖^2)) := by
    have hi := (dir_smooth hη i).continuous
    have hj := (dir_smooth hp j).continuous
    have hil := (dir_smooth (dir_smooth hη i) l).continuous
    have hjl := (dir_smooth (dir_smooth hp j) l).continuous
    have ha := wallSq_mul hi hjl (fun x hx => (hK i l x hx).1) (h hp hz l j).2
    have hb := wallSq_mul hil hj (fun x hx => (hK i l x hx).2) (h hp hz l j).1
    unfold Q
    rw [show dir l (fun x => dir i η x * dir j p x) =
      fun x => dir i η x * dir l (dir j p) x + dir l (dir i η) x * dir j p x from by
        funext x
        rw [dir_mul (dir_smooth hη i) (dir_smooth hp j),mul_comm (dir j p x)]]
    exact wallSq_add (hi.mul hjl) (hil.mul hj) ha hb
  have hr (i j) := (rotation_smooth (hQ i j) i j).continuous
  have hm (i) := wallSq_sum (hr i) (fun j => wallSq_rotation (hQ i j) i j (hd i j))
  have he := wallSq_sum (fun i => continuous_finsetSum _ (fun j _ => hr i j)) hm
  rw [wallError,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (he.trans_eq ?_) hs.le
  ring

end NavierStokes.Observability.Heat
