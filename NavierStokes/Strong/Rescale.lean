module

public import NavierStokes.Strong.Stability
public import NavierStokes.Strong.Clock
public import NavierStokes.Strong.Implicit
import Mathlib.Tactic.Module

/-! # Smooth data and time parameters for the free flow -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}


variable {N : V →L[ℝ] H →L[ℝ] H} {A : LinearFlow i a b} (R : Response A N)

variable {r c : ℝ}

theorem Solver.smooth {R : Response A N} (S : Solver R r)
    {z : Data V H a b} (hz : ‖z‖ < r) : ContDiffAt ℝ ∞ S.value z := by
  have hl : LipschitzOnWith 2 S.value (Metric.closedBall 0 r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm,dist_eq_norm]
    simpa using S.stable x y (mem_closedBall_zero_iff.mp hx)
      (mem_closedBall_zero_iff.mp hy)
  have hn : Metric.closedBall (0 : Data V H a b) r ∈ 𝓝 z :=
    Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hz)
  refine smooth_data S.small ((S.bound z hz.le).trans (by gcongr))
    (hl.continuousOn.continuousAt hn) ?_
  filter_upwards [hn] with y hy using S.fixed _ (mem_closedBall_zero_iff.mp hy)

def Response.G : Data V H a b →L[ℝ] Data V H a b :=
  (ContinuousLinearMap.inr ℝ V _).comp A.elliptic

def Response.Scaled (x : V) (c : ℝ) (y : Data V H a b) : Prop :=
  y = (x,0) + c • (R.L y + R.B y y) + (1-c) • G (A := A) y

theorem Solver.time_family {R : Response A N} (S : Solver R r) {x : V} (hx : ‖x‖ ≤ r) :
    ∃ φ : ℝ → Data V H a b, φ 1 = S.value (x,0) ∧ ContDiffAt ℝ ∞ φ 1 ∧
      ∀ᶠ c in 𝓝 (1 : ℝ), R.Scaled x c (φ c) := by
  have hz : ‖(x,(0 : Force H a b))‖ ≤ r := by
    rwa [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg x)]
  exact smooth_rescale (Response.G (A := A)) S.small ((S.bound _ hz).trans (by gcongr))
    (S.fixed _ hz)

namespace Response

variable {R} {x : V} {y : Data V H a b}

omit [CompleteSpace V] [CompleteSpace H] in
theorem Scaled.initial (h : R.Scaled x c y) : y.1 = x := by
  have he : y.1 = x + c • ((0 : V)+0) + (1-c) • (0 : V) := congrArg Prod.fst h
  simpa using he

omit [CompleteSpace V] [CompleteSpace H] in
theorem Scaled.equation (h : R.Scaled x c y) (hc : 0 < c) :
    ∀ᵐ t ∂timeMeasure a b, c⁻¹ • A.rate y t + A.elliptic y t =
      i (A.velocity y t) - N (A.velocity y t) (A.elliptic y t) := by
  have he : y.2 = 0 + c • (R.mass y + -(R.conv y y)) + (1-c) • A.elliptic y :=
    congrArg Prod.snd h
  rw [zero_add,← sub_eq_add_neg] at he
  have hy : c⁻¹ • A.rate y + A.elliptic y = R.mass y - R.conv y y := by
    have hrate : A.rate y = y.2 - A.elliptic y := by
      change A.rate y = y.2 - (y.2 - A.rate y)
      abel
    rw [hrate,he,sub_smul,one_smul,add_sub_assoc,sub_sub_cancel_left,
      smul_add,smul_neg,inv_smul_smul₀ hc.ne',inv_smul_smul₀ hc.ne']
    abel
  filter_upwards [Lp.coeFn_add (c⁻¹ • A.rate y) (A.elliptic y),Lp.coeFn_smul c⁻¹ (A.rate y),
    Lp.coeFn_sub (R.mass y) (R.conv y y),R.mass_eq y,R.conv_eq y y] with t h₁ h₂ h₃ hm hb
  rw [Pi.add_apply,h₂,Pi.smul_apply] at h₁
  rw [← h₁,hy,h₃,Pi.sub_apply,hm,hb]

theorem Scaled.solution (h : R.Scaled x c y) (hc : 0 < c) :
    Solution i N a (dilate a c b) x 0
      (fun t => A.velocity y (dilate a c⁻¹ t))
      (fun t => c⁻¹ • A.rate y (dilate a c⁻¹ t))
      (fun t => A.elliptic y (dilate a c⁻¹ t)) := by
  have hy := A.solution y
  refine ⟨?_,((A.continuous y).comp (dilate_continuous _ _)).continuousOn,
    dilate_memLp hc (Lp.memLp _),?_,?_,dilate_ae hc (A.adjoint y),?_⟩
  · rw [dilate_start]
    exact hy.initial.trans h.initial
  · exact ((Lp.memLp _).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      (dilate_measure a b hc)
  · intro t ht
    rw [dilate_integral hc ht.1,← h.initial]
    exact hy.primitive _ (dilate_maps a b hc ht)
  · simp only [Pi.zero_apply,zero_add]
    exact dilate_ae hc (h.equation hc)

end Response
end NavierStokes.Strong
