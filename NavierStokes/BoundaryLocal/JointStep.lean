module

public import NavierStokes.Strong.Field
public import NavierStokes.Stokes.NormalBoundary
import Mathlib.Tactic.Positivity

/-! # Bounds on joint Fréchet derivatives up to a smooth spatial wall -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong

variable {d : ℕ} {D : Domain d} {I : Set ℝ}
    {g : ℝ → List (Fin d) → D.Bulk ℝ} {p : SpaceTime d}

theorem spacetime_norm_le (A : SpaceTime d →L[ℝ] ℝ) :
    ‖A‖ ≤ ‖A (1,0)‖ + ∑ i, ‖A (0,axis i)‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro z
  let P := ContinuousLinearMap.inr ℝ ℝ (Point d)
  have he : A z = z.1 • A (1,0) + (A ∘L P) z.2 := by
    rw [← map_smul,ContinuousLinearMap.comp_apply,← map_add]
    simp [P]
  rw [he,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _)
  exact ((A ∘L P).le_opNorm _).trans (mul_le_mul (opNorm_le_sum_axis _)
    (norm_snd_le z) (norm_nonneg _) (by positivity))

variable [NeZero d]

theorem joint_step (h : Tower D I g) (ho : IsOpen I)
    (hp : p ∈ I ×ˢ closure D.carrier) (l : List (Fin d)) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ (k+1) (joint g l) (I ×ˢ closure D.carrier) p‖ ≤
      ‖iteratedFDerivWithin ℝ k (joint (dt g) l) (I ×ˢ closure D.carrier) p‖ +
      ∑ i, ‖iteratedFDerivWithin ℝ k (joint g (i::l)) (I ×ˢ closure D.carrier) p‖ := by
  have hd := (ho.uniqueDiffOn (𝕜 := ℝ)).prod D.uniqueDiffOn_closure
  rw [← norm_iteratedFDerivWithin_fderivWithin hd hp]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let K := I ×ˢ closure D.carrier
  let F := fderivWithin ℝ (joint g l) K
  have hs : ContDiffOn ℝ ∞ F K := (h.joint_smooth ho l).fderivWithin hd (by simp)
  have he (e : SpaceTime d) (f : SpaceTime d → ℝ)
      (hf : ∀ q ∈ K, f q = jointDiff g l q e) :
      ‖iteratedFDerivWithin ℝ k F K p v e‖ ≤
        ‖iteratedFDerivWithin ℝ k f K p‖ * ∏ i, ‖v i‖ := by
    let A := ContinuousLinearMap.apply ℝ ℝ e
    have heq : EqOn f (A ∘ F) K := by
      intro q hq
      change f q = fderivWithin ℝ (joint g l) K q e
      rw [(h.joint_deriv ho l hq).fderivWithin (hd q hq)]
      exact hf q hq
    rw [iteratedFDerivWithin_congr heq hp,
      A.iteratedFDerivWithin_comp_left (hs p hp) hd hp (by simp)]
    exact ContinuousMultilinearMap.le_opNorm
      (A.compContinuousMultilinearMap (iteratedFDerivWithin ℝ k F K p)) v
  refine (spacetime_norm_le _).trans ?_
  rw [add_mul,Finset.sum_mul]
  refine add_le_add (he (1,0) _ ?_) (Finset.sum_le_sum fun i _ => he (0,axis i) _ ?_)
  · intro q _
    simp [jointDiff]
  · intro q _
    simp [jointDiff,joint]

end NavierStokes.Linear
