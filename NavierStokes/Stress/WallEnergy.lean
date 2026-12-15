module

public import NavierStokes.Stress.WallGraphTrace
import Mathlib.Tactic.Ring

/-! # Continuity of the signed wall energy in the L² trace topology -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions BoundedContinuousFunction ENNReal

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (K : C(Point d,Point d))

def wallEnergy (u : D.WaveTraceSpace) : ℝ :=
  -(1/4 : ℝ) * ∫ x, ⟪D.normal x,K x⟫ * ∑ i, (u i x)^2 ∂D.surface

theorem wallEnergy_continuous : Continuous (D.wallEnergy K) := by
  let a := fun x => ⟪D.normalExtension x,K x⟫
  have hc : Continuous a := D.normalExtension_smooth.continuous.inner K.continuous
  have hs : HasCompactSupport a := by
    apply D.normalExtension_compact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    exact subset_tsupport _ (fun h => hx (by simp [a,h]))
  have hm := hc.memLp_top_of_hasCompactSupport hs D.surface
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).holderL D.surface ⊤ 2 2 (hm.toLp _)
  have he (u : D.Wall ℝ) : ⇑(L u) =ᵐ[D.surface] fun x => ⟪D.normal x,K x⟫ * u x := by
    refine ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).coeFn_holder (r := 2)
      (hm.toLp _) u).trans ?_
    filter_upwards [hm.coeFn_toLp,D.ae_boundary] with x hx hy
    rw [hx,show a x = _ from congrArg (fun n => ⟪n,K x⟫) (D.normalExtension_eq hy)]
    rfl
  let F := fun u : D.WaveTraceSpace => -(1/4 : ℝ) * ∑ i, ⟪u i,L (u i)⟫
  have hF : Continuous F :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).inner (𝕜 := ℝ) (L.continuous.comp (continuous_apply i)))
  refine hF.congr fun u => ?_
  unfold F wallEnergy
  congr 1
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => L2.integrable_inner (𝕜 := ℝ) (u i) (L (u i)))]
  apply integral_congr_ae
  filter_upwards [eventually_all.mpr (fun i => he (u i))] with x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hx i]
  simp only [RCLike.inner_apply,starRingEnd_apply,star_trivial]
  ring

theorem wallEnergy_ae (u : D.WaveTraceSpace) (F : Point d → Point d)
    (he : ∀ i, ⇑(u i) =ᵐ[D.surface] fun x => F x i) :
    D.wallEnergy K u = -(1/4 : ℝ) * ∫ x, ⟪D.normal x,K x⟫ * ‖F x‖ ^ 2 ∂D.surface := by
  unfold wallEnergy
  congr 1
  apply integral_congr_ae
  filter_upwards [eventually_all.mpr he] with x hx
  simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,hx]

variable [NeZero d]

theorem wallEnergy_wave (hK : D.RigidTest K) (v : Point d) (H : 𝓓(D.region, ℝ)) :
    D.wallEnergy K (D.neumannWall (D.testScalar (D.waveSource v H))) =
      (Area.surfaceScale d : ℝ) * ∫ x, ⟪meanForce (D.waveVelocity v H) x,K x⟫ ∂D.bulk := by
  rw [D.wallEnergy_ae K _ _ (D.neumannWall_test _),D.waveForce_moment _ _ hK]

theorem wallEnergy_lap {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw : ∀ y ∈ frontier D.carrier, fderiv ℝ f y (D.normal y) = 0) :
    D.wallEnergy K (D.neumannWall (D.ambient (Potential.lap f))) =
      -(1/4 : ℝ) * ∫ x, ⟪D.normal x,K x⟫ * ‖gradient f x‖ ^ 2 ∂D.surface := by
  apply D.wallEnergy_ae
  intro i
  filter_upwards [D.neumannWall_lap hf hw i] with x hx
  rw [hx,← inner_gradient_left]
  simp [axis,EuclideanSpace.inner_single_right,-inner_gradient_left]

end NavierStokes.Domain
