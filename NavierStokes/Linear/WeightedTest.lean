module

public import NavierStokes.Linear.WeightedAlgebra
public import NavierStokes.Linear.Temporal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing the form equation and its time derivative

The right hand side of the differentiated equation includes the
derivative of the drift. All derivatives are taken in the open
time interval.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Weighted

structure Pair (K l : ℝ) (U W D W₁ D₁ : ℝ → ℝ) : Prop where
  mass : ContinuousOn U (Icc 0 l)
  form : ContinuousOn W (Ioo 0 l)
  diss : ContinuousOn D (Ioo 0 l)
  form₁ : ContinuousOn W₁ (Ioo 0 l)
  diss₁ : ContinuousOn D₁ (Ioo 0 l)
  diff : DifferentiableOn ℝ W (Ioo 0 l)
  diff₁ : DifferentiableOn ℝ W₁ (Ioo 0 l)
  base : ∀ t ∈ Ioo 0 l, Test K (U t) (W t) (D t) 0 (deriv W t)
  next : ∀ t ∈ Ioo 0 l, Test K (D t) (W₁ t) (D₁ t) (W t) (deriv W₁ t)

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {l t M K : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {w : ℝ → V} {d : ℝ → H}

private theorem test_form {f : H} {E : ℝ} (hK : 1 ≤ K)
    (he : 0 ≤ E) (hw : DifferentiableAt ℝ w t)
    (eq : ∀ z, ⟪z,w t⟫ = ⟪i z,f-i (deriv w t)⟫)
    (hb : ‖f‖^2 ≤ K*(‖w t‖^2+E)) :
    Test K (‖i (w t)‖^2) (‖w t‖^2) (‖i (deriv w t)‖^2) E
      (deriv (fun s => ‖w s‖^2) t) := by
  refine ⟨sq_nonneg _,sq_nonneg _,sq_nonneg _,he,?_,?_⟩
  · have h := eq (deriv w t)
    rw [inner_sub_right,real_inner_self_eq_norm_sq] at h
    rw [hw.hasDerivAt.norm_sq.deriv,real_inner_comm (deriv w t),h]
    linarith only [hb,norm_sub_sq_real (i (deriv w t)) f,sq_nonneg ‖i (deriv w t)-f‖]
  have h := eq (w t)
  rw [real_inner_self_eq_norm_sq] at h
  have hu := h.le.trans (real_inner_le_norm _ _)
  have hv : ‖f-i (deriv w t)‖^2 ≤ 2*K*(‖w t‖^2+‖i (deriv w t)‖^2+E) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith only [hb,sq_nonneg (‖f‖-‖i (deriv w t)‖),
      le_mul_of_one_le_left (sq_nonneg ‖i (deriv w t)‖) hK]
  refine (pow_le_pow_left₀ (sq_nonneg _) hu 2).trans ?_
  rw [mul_pow,mul_comm (2*K),mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

def constant (M : ℝ) := 1 + 2*M^2

theorem constant_lower (M : ℝ) : 1 ≤ constant M :=
  le_add_of_nonneg_right (by positivity)

private theorem op_sq {A : V →L[ℝ] H} (h : ‖A‖ ≤ M) (z : V) :
    ‖A z‖^2 ≤ M^2*‖z‖^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) 2

private theorem op_sum {A C : V →L[ℝ] H} (hA : ‖A‖ ≤ M) (hC : ‖C‖ ≤ M) (z u : V) :
    ‖A z+C u‖^2 ≤ constant M*(‖u‖^2+‖z‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  unfold constant
  nlinarith only [op_sq hA z,op_sq hC u,sq_nonneg (‖A z‖-‖C u‖),sq_nonneg ‖u‖,sq_nonneg ‖z‖]

variable [CompleteSpace V] [CompleteSpace H]
    (hc : IsCompactOperator i) (hi : Function.Injective i) (hB : ContDiff ℝ ∞ B)
    (h : Solution i B 0 l x 0 w d)

include hc hi hB h in
theorem equation (ht : t ∈ Ioo 0 l) (z : V) :
    ⟪z,w t⟫ = ⟪i z,B t (w t)-i (deriv w t)⟫ := by
  have hd := ((h.time_smooth hc hi hB).differentiableOn (by simp)).differentiableAt
    (isOpen_Ioo.mem_nhds ht)
  have he := h.elliptic hc hi hB ht z
  rw [load,(i.hasFDerivAt.comp_hasDerivAt _ hd.hasDerivAt).deriv,inner_sub_right] at he
  linarith only [he]

include hc hi hB h in
theorem equation_deriv (ht : t ∈ Ioo 0 l) (z : V) :
    ⟪z,deriv w t⟫ =
      ⟪i z,deriv B t (w t)+B t (deriv w t)-i (deriv (deriv w) t)⟫ := by
  have hw := h.time_smooth hc hi hB
  have hv := hw.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  have hz := isOpen_Ioo.mem_nhds ht
  have hd := ((hw.differentiableOn (by simp)).differentiableAt hz).hasDerivAt
  have he := ((hv.differentiableOn (by simp)).differentiableAt hz).hasDerivAt
  have heq : (fun s => ⟪i z,B s (w s)-i (deriv w s)⟫) =ᶠ[𝓝 t] (fun s => ⟪z,w s⟫) := by
    filter_upwards [hz] with s hs using (equation hc hi hB h hs z).symm
  have hl := (HasDerivAt.inner ℝ (hasDerivAt_const t z) hd).congr_of_eventuallyEq heq
  have hR := HasDerivAt.inner ℝ (hasDerivAt_const t (i z))
    ((((hB.differentiable (by simp) t).hasDerivAt.clm_apply hd)).sub
      (i.hasFDerivAt.comp_hasDerivAt _ he))
  simpa only [inner_zero_left,add_zero] using hl.unique hR

include hc hi hB h in
theorem pair_of_solution
    (hb : ∀ t ∈ Ioo 0 l, ‖B t‖ ≤ M ∧ ‖deriv B t‖ ≤ M) :
    Pair (constant M) l (fun t => ‖i (w t)‖^2) (fun t => ‖w t‖^2)
      (fun t => ‖i (deriv w t)‖^2) (fun t => ‖deriv w t‖^2)
      (fun t => ‖i (deriv (deriv w) t)‖^2) := by
  have hw := h.time_smooth hc hi hB
  have hv := hw.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  have he := hv.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  have hu := (i.continuous.comp_continuousOn h.strong.continuous).norm.pow 2
  have hd := (i.continuous.comp_continuousOn hv.continuousOn).norm.pow 2
  have hf := (i.continuous.comp_continuousOn he.continuousOn).norm.pow 2
  have ha (t) (ht : t ∈ Ioo 0 l) := (hw.differentiableOn (by simp)).differentiableAt
    (isOpen_Ioo.mem_nhds ht)
  have hg (t) (ht : t ∈ Ioo 0 l) := (hv.differentiableOn (by simp)).differentiableAt
    (isOpen_Ioo.mem_nhds ht)
  refine ⟨hu,hw.continuousOn.norm.pow 2,hd,hv.continuousOn.norm.pow 2,hf,
    fun t ht => (ha t ht).hasDerivAt.norm_sq.differentiableAt.differentiableWithinAt,
    fun t ht => (hg t ht).hasDerivAt.norm_sq.differentiableAt.differentiableWithinAt,?_,?_⟩
  · intro t ht
    refine test_form (constant_lower M) le_rfl (ha t ht) (equation hc hi hB h ht) ?_
    rw [add_zero]
    exact (op_sq (hb t ht).1 _).trans
      (mul_le_mul_of_nonneg_right (by unfold constant; nlinarith) (sq_nonneg _))
  · intro t ht
    exact test_form (constant_lower M) (sq_nonneg _) (hg t ht)
      (equation_deriv hc hi hB h ht) (op_sum (hb t ht).2 (hb t ht).1 _ _)

end NavierStokes.Linear.Weighted
