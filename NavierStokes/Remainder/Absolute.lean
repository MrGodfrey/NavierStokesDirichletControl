module

public import NavierStokes.Remainder.Correction
public import NavierStokes.Linear.Mass
import Mathlib.Tactic.Ring

/-! # Absolute continuity of the corrected energy along the bulk path -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

open Energy AbsolutelyContinuousOnInterval

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ}

theorem ac_eval {P : ℝ → V →L[ℝ] H} {u : ℝ → V}
    (hf : AbsolutelyContinuousOnInterval P a b) (hg : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t => P t (u t)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  unfold AbsolutelyContinuousOnInterval at hf hg
  apply squeeze_zero' ?_ ?_ (by simpa using (hg.const_mul C).add (hf.const_mul D))
  · exact Eventually.of_forall <| fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)
  rw [eventually_inf_principal]
  filter_upwards with (n,I) hnI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  gcongr with i hi
  let x := (I i).1
  let y := (I i).2
  refine (dist_triangle _ (P x (u y)) _).trans ?_
  simp only [disjWithin, mem_ofPred_eq] at hnI
  simp only [dist_eq_norm]
  refine add_le_add ?_ ?_
  · change ‖P x (u x) - P x (u y)‖ ≤ C * ‖u x - u y‖
    rw [← map_sub]
    exact ((P x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hC _ (hnI.1 i hi).1) (norm_nonneg _))
  · change ‖(P x - P y) (u y)‖ ≤ D * ‖P x - P y‖
    rw [mul_comm]
    exact ((P x-P y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hD _ (hnI.1 i hi).2) (norm_nonneg _))

variable [CompleteSpace V] [CompleteSpace H]
    {i : V →L[ℝ] H} {δ : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}

theorem Evolution.corrected_ac (h : Evolution i N B a b x f w d g)
    (hab : a ≤ b) {P : ℝ → H →L[ℝ] H} (hp : AbsolutelyContinuousOnInterval P a b) :
    AbsolutelyContinuousOnInterval (corrected i δ P w) a b := by
  have hv := h.stokes.ac hab
  have hx := (smoothing (graph i δ)).lipschitzWith.comp_absolutelyContinuousOnInterval hv
  have hsq := (ac_inner_paths hv hv).const_mul (1/2)
  have hc := (ac_inner_paths (ac_eval hp hx) hx).const_mul δ
  unfold corrected
  simpa only [corrected,modifiedEnergy,Pi.add_def,Function.comp_def,
    real_inner_self_eq_norm_sq,div_eq_mul_inv,one_mul,mul_comm ((2:ℝ)⁻¹)] using hsq.add hc

end NavierStokes.Remainder
