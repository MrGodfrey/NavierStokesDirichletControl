module

public import NavierStokes.Strong.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Small time in the nonlinear Stokes equation

First choose the relative bound on the elliptic variable. Only its lower
order remainder has to be controlled by the length of the interval.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong


variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}


variable {N : V →L[ℝ] H →L[ℝ] H} {A : LinearFlow i a b} (R : Response A N)

abbrev bnorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →L[ℝ] X →L[ℝ] X) : ℝ := ‖F‖

namespace Response

def L : Data V H a b →L[ℝ] Data V H a b :=
  (ContinuousLinearMap.inr ℝ V _).comp R.mass

def B : Data V H a b →L[ℝ] Data V H a b →L[ℝ] Data V H a b :=
  (ContinuousLinearMap.compL ℝ _ _ _ (ContinuousLinearMap.inr ℝ V _)).comp (-R.conv)

omit [CompleteSpace V] [CompleteSpace H] in
theorem L_le : ‖R.L‖ ≤ 2 * ‖i‖ * Real.sqrt (b-a) := by
  refine R.L.opNorm_le_bound (by positivity) fun z => ?_
  obtain ⟨g,hg,hb⟩ := mass_bound A z
  have he : R.mass z = g := Lp.ext (by
    filter_upwards [R.mass_eq z,hg] with t ht ht' using ht.trans ht'.symm)
  change ‖((0 : V),R.mass z)‖ ≤ _
  rwa [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),he]

theorem B_le {ε K : ℝ} (he : 0 ≤ ε) (hK : 0 ≤ K)
    (h : ∀ u g, ‖N u g‖ ≤ ‖u‖ * (ε * ‖g‖ + K * ‖ContinuousLinearMap.adjoint i g‖)) :
    bnorm R.B ≤ 6 * ε + 4 * K * Real.sqrt (b-a) := by
  refine ContinuousLinearMap.opNorm_le_bound₂ R.B (by positivity) fun x y => ?_
  change ‖((0 : V),-(R.conv x y))‖ ≤ _
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_neg]
  have ha : ∀ᵐ t ∂timeMeasure a b, ‖R.conv x y t‖ ≤
      (2 * ‖x‖ * ε) * ‖A.elliptic y t‖ + 2 * ‖x‖ * (K * (2 * ‖y‖)) := by
    filter_upwards [R.conv_eq x y,A.adjoint y] with t ht had
    rw [ht]
    refine (h _ _).trans ?_
    rw [had,mul_assoc,← mul_add]
    gcongr
    · exact A.velocity_le _ _
    · exact A.velocity_le _ _
  obtain ⟨g,hg,hb⟩ := norm_dominated A.ordered (A.elliptic y) (by positivity) (by positivity)
    (Lp.memLp _).aestronglyMeasurable ha
  rw [← show g = R.conv x y from Lp.ext hg]
  refine hb.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (A.elliptic_le y) (by positivity)) le_rfl).trans_eq ?_
  ring
end Response

theorem Relative.small_time (h : Relative i N) {r : ℝ} (hr : 0 ≤ r) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a b : ℝ} {A : LinearFlow i a b} (R : Response A N),
      b-a < T → ‖R.L‖ + 4 * bnorm R.B * r ≤ 1/2 := by
  let ε := 1 / (96 * (r+1))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,hb⟩ := h ε hε
  let m := fun t : ℝ => 2 * ‖i‖ * Real.sqrt t + 4 * (6 * ε + 4 * K * Real.sqrt t) * r
  have hc : Continuous m := by unfold m; fun_prop
  have hm : m 0 < 1/2 := by
    have he : ε * (96 * (r+1)) = 1 := div_mul_cancel₀ _ (by positivity)
    simp only [m,Real.sqrt_zero,mul_zero,zero_add,add_zero]
    linarith
  obtain ⟨T,hT,ht⟩ := Metric.eventually_nhds_iff.mp ((hc.tendsto 0).eventually (gt_mem_nhds hm))
  refine ⟨T,hT,fun {a b} {A} R hlen => ?_⟩
  have hl := ht (y := b-a) (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr A.ordered)])
  refine le_trans ?_ hl.le
  exact add_le_add R.L_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (R.B_le hε.le hK hb) (by norm_num)) hr)

end NavierStokes.Strong
