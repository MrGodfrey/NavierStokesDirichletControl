module

public import NavierStokes.Linear.WeightedEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The unprojected stationary force and its derivative

We first bound both L² loads by the square root of the sum of the
four squared norms already controlled by the time weights.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Weighted

section Bounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : E} {r c k : ℝ}

theorem map_le (A : E →L[ℝ] F) (hu : ‖u‖ ≤ c*r) :
    ‖A u‖ ≤ ‖A‖*c*r :=
  (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm)

omit [NormedSpace ℝ E] in
theorem sub_le (hu : ‖u‖ ≤ c*r) (hv : ‖v‖ ≤ k*r) :
    ‖u-v‖ ≤ (c+k)*r :=
  (norm_sub_le _ _).trans ((add_le_add hu hv).trans_eq (add_mul _ _ _).symm)

end Bounds

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {l t M : ℝ} {B : ℝ → V →L[ℝ] H}
    {w : ℝ → V}

def sumEnergy (i : V →L[ℝ] H) (w : ℝ → V) : ℝ → ℝ :=
  total (fun t => ‖w t‖^2) (fun t => ‖i (deriv w t)‖^2)
    (fun t => ‖deriv w t‖^2) (fun t => ‖i (deriv (deriv w) t)‖^2)

theorem sum_nonneg (i : V →L[ℝ] H) (w : ℝ → V) (t : ℝ) : 0 ≤ sumEnergy i w t := by
  unfold sumEnergy total
  positivity

theorem load_deriv (i : V →L[ℝ] H) (hB : ContDiff ℝ ∞ B)
    (hw : ContDiffOn ℝ ∞ w (Ioo 0 l)) (ht : t ∈ Ioo 0 l) :
    deriv (load i B w) t =
      deriv B t (w t)+B t (deriv w t)-i (deriv (deriv w) t)-i (deriv w t) := by
  have hv := hw.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  have hd (s) (hs : s ∈ Ioo 0 l) :=
    ((hw.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
  have he := ((hv.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hq : HasDerivAt (deriv (i ∘ w)) (i (deriv (deriv w) t)) t := by
    apply (i.hasFDerivAt.comp_hasDerivAt _ he).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using
      (i.hasFDerivAt.comp_hasDerivAt _ (hd s hs)).deriv
  exact ((((hB.differentiable (by simp) t).hasDerivAt.clm_apply (hd t ht)).sub hq).sub
    (i.hasFDerivAt.comp_hasDerivAt _ (hd t ht))).deriv

def loadCost (i : V →L[ℝ] H) (M : ℝ) := (M+M+1)+‖i‖

theorem load_bound (i : V →L[ℝ] H) (hB : ContDiff ℝ ∞ B)
    (hw : ContDiffOn ℝ ∞ w (Ioo 0 l)) (ht : t ∈ Ioo 0 l)
    (hb : ‖B t‖ ≤ M ∧ ‖deriv B t‖ ≤ M) :
    ‖load i B w t‖ ≤ loadCost i M * Real.sqrt (sumEnergy i w t) ∧
    ‖deriv (load i B w) t‖ ≤ loadCost i M * Real.sqrt (sumEnergy i w t) := by
  let S := Real.sqrt (sumEnergy i w t)
  have hp : 0 ≤ S := Real.sqrt_nonneg _
  have hM := (norm_nonneg _).trans hb.1
  have hs : S^2 = ‖w t‖^2 + ‖i (deriv w t)‖^2 + ‖deriv w t‖^2 + ‖i (deriv (deriv w) t)‖^2 :=
    Real.sq_sqrt (sum_nonneg i w t)
  have h₁ : ‖w t‖ ≤ S := le_of_sq_le_sq (by
    nlinarith only [hs,sq_nonneg ‖i (deriv w t)‖,
      sq_nonneg ‖deriv w t‖,sq_nonneg ‖i (deriv (deriv w) t)‖]) hp
  have h₂ : ‖i (deriv w t)‖ ≤ S := le_of_sq_le_sq (by
    nlinarith only [hs,sq_nonneg ‖w t‖,
      sq_nonneg ‖deriv w t‖,sq_nonneg ‖i (deriv (deriv w) t)‖]) hp
  have h₃ : ‖deriv w t‖ ≤ S := le_of_sq_le_sq (by
    nlinarith only [hs,sq_nonneg ‖w t‖,
      sq_nonneg ‖i (deriv w t)‖,sq_nonneg ‖i (deriv (deriv w) t)‖]) hp
  have h₄ : ‖i (deriv (deriv w) t)‖ ≤ S := le_of_sq_le_sq (by
    nlinarith only [hs,sq_nonneg ‖w t‖,
      sq_nonneg ‖i (deriv w t)‖,sq_nonneg ‖deriv w t‖]) hp
  have hstep {A : V →L[ℝ] H} {u : V} (ha : ‖A‖ ≤ M) (hu : ‖u‖ ≤ S) : ‖A u‖ ≤ M*S :=
    (A.le_opNorm _).trans (mul_le_mul ha hu (norm_nonneg _) hM)
  have hd := (hw.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have h' : ‖deriv (i ∘ w) t‖ ≤ 1*S := by
    rw [(i.hasFDerivAt.comp_hasDerivAt _ hd.hasDerivAt).deriv,one_mul]
    exact h₂
  have h'' : ‖deriv B t (w t)+B t (deriv w t)‖ ≤ (M+M)*S :=
    (norm_add_le _ _).trans ((add_le_add (hstep hb.2 h₁) (hstep hb.1 h₃)).trans_eq
      (add_mul _ _ _).symm)
  rw [load_deriv i hB hw ht]
  constructor
  · exact sub_le (sub_le ((hstep hb.1 h₁).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) hp)) h')
      ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
  · exact sub_le (sub_le h'' (by rwa [one_mul]))
      ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)))

end NavierStokes.Linear.Weighted
