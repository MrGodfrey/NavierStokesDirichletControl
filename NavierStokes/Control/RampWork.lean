module

public import NavierStokes.Control.RampLoad
public import NavierStokes.Control.DriftWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Work during the rising and stationary portions of the boundary lift

Only the projected difference enters the cost of the fast motion.
The coefficient on the stationary part is chosen before the incoming
field is known.
-/

@[expose] public section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
  (w : D.VGraph) (y : D.gradientGraph (Point d))

theorem lift_speed_work {h t : ℝ} (hh : 0 < h) (ht : t ∈ Ioo 0 h) (v : D.VGraph) :
    -D.load (Pressure.liftSpeed w y h t) v ≤
      (‖D.projectV (D.VEmbed w - y.val.fst)‖ / h) * ‖D.VEmbed v‖ := by
  rw [Pressure.liftSpeed,indicator_of_mem ht,D.load_apply, real_inner_comm,
    liftPath_test _ _ (D.VEmbed_mem v)]
  refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans_eq ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le, map_sub, map_sub,
    norm_sub_rev (D.projectV y.val.fst), div_eq_inv_mul, mul_comm ‖D.VEmbed v‖]

theorem liftGraph_rescale (h t : ℝ) :
    D.liftGraph w y h t = D.liftGraph w y 1 (t/h) := by
  simp only [liftGraph,div_one]

theorem liftGraph_hold {h t : ℝ} (hh : 0 < h) (ht : h ≤ t) :
    D.liftGraph w y h t = y := by
  simp only [liftGraph,min_eq_right ((one_le_div hh).mpr ht),sub_self,zero_smul,one_smul,zero_add]

theorem hold_driftForce {h t : ℝ} (hh : 0 < h) (ht : h ≤ t) (v : D.VGraph) :
    D.rampLoad hd w y h t + D.rampDrift hd w y h t (D.VEmbedFour hd v) =
      D.stationaryLoad hd y + D.liftDrift hd y (D.VEmbedFour hd v) := by
  have he : D.load (Pressure.liftSpeed w y h t) = 0 := by
    rw [Pressure.liftSpeed, indicator_of_notMem (show t ∉ Ioo 0 h from fun he => he.2.not_ge ht)]
    apply ContinuousLinearMap.ext
    intro z
    rw [load_apply,inner_zero_left,zero_apply]
  rw [rampLoad,rampDrift,D.liftGraph_hold w y hh ht,he,sub_zero]

private theorem bound_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ → StrongDual ℝ E} (h : Continuous q) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc 0 1, 8 * ‖q t‖ ^ 2 ≤ R := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) h.continuousOn
  exact ⟨8 * C ^ 2,by positivity,fun t ht =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC t ht) 2) (by norm_num)⟩

theorem rampWork_bound :
    ∃ α R : ℝ, 0 ≤ α ∧ 0 ≤ R ∧ ∀ h : ℝ, 0 < h → ∀ t ∈ Ioo 0 h, ∀ v : D.VGraph,
      2 * (D.rampLoad hd w y h t + D.rampDrift hd w y h t (D.VEmbedFour hd v)) v +
        2 * ‖D.VEmbed v‖ ^ 2 ≤ ‖v‖ ^ 2 / 2 + α * ‖D.VEmbed v‖ ^ 2 + R +
        2 * (‖D.projectV (D.VEmbed w - y.val.fst)‖ / h) * ‖D.VEmbed v‖ := by
  obtain ⟨α,hα,ha⟩ := D.driftWork_le hd (D.continuous_rampDrift hd w y 1).continuousOn
  obtain ⟨R,hR,hr⟩ := bound_dual (E := D.VGraph)
    (q := D.stationaryLoad hd ∘ D.liftGraph w y 1)
    ((D.continuous_stationaryLoad hd).comp (D.continuous_liftGraph w y 1))
  refine ⟨α,R,hα,hR,fun h hh t ht v => ?_⟩
  have hm : t/h ∈ Icc 0 1 := ⟨(div_pos ht.1 hh).le,(div_le_one hh).mpr ht.2.le⟩
  have hu := ha (t/h) hm (D.stationaryLoad hd (D.liftGraph w y 1 (t/h))) v
  have hq := hr (t/h) hm
  rw [Function.comp_apply] at hq
  rw [rampDrift,add_apply] at hu
  rw [rampLoad,rampDrift, D.liftGraph_rescale,add_apply,sub_apply]
  linarith only [hu,hq,D.lift_speed_work w y hh ht v]

end NavierStokes.Domain
