module

public import NavierStokes.Linear.SmoothingField
public import NavierStokes.Spaces.Translation
public import NavierStokes.Spaces.KernelError
import Mathlib.Tactic.Positivity

/-! # Moving the spatial mollifier onto a zero-trace test -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

variable {n : ℕ} [NeZero n] {D : Domain n} {a b c s h σ : ℝ}
    {G : Background n} {S K : Set (Point n)} {f : ℝ → D.Velocity}

open Metric
attribute [local instance] compactCarrier

def spatial (n : ℕ) [NeZero n] (hσ : 0 < σ) : Kernel n :=
  ⟨k σ,smooth σ,compact _ hσ,nonneg hσ,mass _ hσ⟩

theorem spatial_eq (hσ : 0 < σ) (v : D.Velocity) :
    average (bulk_mem D) σ v = (spatial n hσ).approx v := by
  apply Lp.ext
  refine (average_ae _ _ _).trans (EventuallyEq.trans ?_ (Kernel.approx_ae _ _).symm)
  filter_upwards with x
  change (∫ y in D.carrier, k σ (x-y) • v y) = ∫ y, k σ (x-y) • D.zeroExtend v y
  rw [← integral_indicator D.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [D.zeroExtend_ae v] with y hy
  rw [hy]
  by_cases h : y ∈ D.carrier
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]

theorem spatial_gap (hσ : 0 < σ) (v : D.VGraph) :
    ‖average (bulk_mem D) σ (D.massInclusion v) - D.massInclusion v‖ ≤ σ * ‖v‖ := by
  rw [spatial_eq hσ]
  refine (spatial n hσ).approx_bound _ (by positivity) fun z hz => ?_
  refine (D.translation_closure v.property.1.2 (-z)).trans ?_
  have hx := support (Point n) hσ hz
  rw [mem_closedBall,dist_zero_right] at hx
  rw [norm_neg]
  exact mul_le_mul hx (WithLp.norm_snd_le D.Velocity v.val) (norm_nonneg _) hσ.le

theorem spatial_pair_error (hσ : 0 < σ) (v : D.VGraph) (w : D.Velocity) :
    |⟪average (bulk_mem D) σ w,D.massInclusion v⟫ - ⟪w,D.massInclusion v⟫| ≤
      ‖w‖ * (σ * ‖v‖) := by
  rw [average_adjoint _ hσ,← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (spatial_gap hσ v) (norm_nonneg _))

theorem spaceL (D : Domain n) (hσ : 0 < σ) :
    ∃ L : D.Velocity →L[ℝ] D.Velocity, ∀ v, L v = average (bulk_mem D) σ v := by
  let A := fun v : D.Velocity => average (bulk_mem D) σ v
  have he (v w : D.Velocity) : ⟪A v,w⟫ = ⟪v,A w⟫ := average_adjoint _ hσ v w
  have ha (v w : D.Velocity) : A (v+w) = A v+A w := by
    refine ext_inner_right ℝ fun z => ?_
    rw [he,inner_add_left,inner_add_left,he,he]
  have hm (c : ℝ) (v : D.Velocity) : A (c • v) = c • A v := by
    refine ext_inner_right ℝ fun z => ?_
    rw [he,real_inner_smul_left,real_inner_smul_left,he]
  let L : D.Velocity →ₗ[ℝ] D.Velocity := ⟨⟨A,ha⟩,hm⟩
  have hb (v : D.Velocity) : ‖L v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    exact average_le (bulk_mem D) hσ Measure.restrict_le_self v
  exact ⟨L.mkContinuous _ hb,fun _ => rfl⟩

end Smoothing
end NavierStokes.Linear
