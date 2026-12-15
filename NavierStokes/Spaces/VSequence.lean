module

public import NavierStokes.Spaces.VPush
import Mathlib.Tactic.Positivity

/-!
# A common sequence of inward deformations and smoothing kernels

The parameters do not depend on the test, input, or derivative direction.
Weak convergence of the output also holds for strongly varying L² inputs.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

namespace InwardFlow

variable (F : D.InwardFlow)

theorem pushVelocity_tendsto {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (u : D.Velocity) :
    Tendsto (fun n => D.pushVelocity u (F.phi_smooth (δ n))) atTop (𝓝 u) := by
  have he : D.pushVelocity u (F.phi_smooth 0) = u := by
    apply Lp.ext
    refine (D.pushVelocity_ae u (F.phi_smooth 0)).trans ?_
    filter_upwards with x
    rw [show F.phi 0 = id from funext F.phi_zero,fderiv_id]
    rfl
  conv_rhs => rw [← he]
  exact D.matrixApply_tendsto (M := fun s => fderiv ℝ (F.phi s))
    (fun _ => F.jacobian_smooth.continuous.continuousAt)
    ((F.phi_smooth 0).continuous_fderiv (by simp)) hd
    (fun _ => (F.phi_smooth _).continuous_fderiv (by simp)) u

variable [NeZero d]

structure Approx where
  δ : ℕ → ℝ
  ε : ℕ → ℝ
  hε : ∀ n, 0 < ε n
  regular : ∀ n, F.regular (δ n)
  anti : ∀ n, AntilipschitzWith 2 (F.phi (δ n))
  inside : ∀ n, F.phi (δ n) '' closure D.carrier +
    tsupport (standardKernel d (hε n)).weight ⊆ D.carrier
  small : Tendsto δ atTop (𝓝 0)
  size : ∀ n, ε n ≤ (1 : ℝ) / (n + 1)
  shift : ∀ n x, dist (F.phi (δ n) x) x < (1 : ℝ) / (n + 1)

theorem approx_exists : Nonempty F.Approx := by
  let r := fun n : ℕ => (1 : ℝ) / (n + 1)
  have hr : ∀ n, 0 < r n := fun n => by unfold r; positivity
  have h (n : ℕ) : ∃ δ b : ℝ, 0 < δ ∧ δ < r n ∧ F.regular δ ∧
      AntilipschitzWith 2 (F.phi δ) ∧ (∀ x, dist (F.phi δ x) x < r n) ∧
      0 < b ∧ cthickening b (F.phi δ '' closure D.carrier) ⊆ D.carrier := by
    have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < r n := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hr n))] with δ hδ hδ'
      exact ⟨hδ,hδ'⟩
    obtain ⟨δ,⟨hp,hδ⟩,h₁,h₂,h₃,b,hb,hb'⟩ := (he.and (F.eventually_regular.and
      (F.eventually_antilipschitz.and ((F.small_shift (hr n)).and
        F.eventually_thickening)))).exists
    exact ⟨δ,b,hp,hδ,h₁,h₂,h₃,hb,hb'⟩
  choose δ b hp hδ h₁ h₂ h₃ hb hb' using h
  refine ⟨δ,fun n => min (b n) (r n),fun n => lt_min (hb n) (hr n),h₁,h₂,?_,
    squeeze_zero (fun n => (hp n).le) (fun n => (hδ n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat,fun n => min_le_right _ _,h₃⟩
  intro n
  rw [standardKernel_support]
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_add.mp hy
  apply hb' n
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ hx
  rw [add_comm,dist_add_self_left]
  rw [mem_closedBall,dist_zero_right] at hz
  exact hz.trans (min_le_left _ _)

namespace Approx

variable {F} (S : F.Approx)

def op (n : ℕ) : D.Velocity →L[ℝ] D.Velocity :=
  D.schurCLM (F.phi_smooth (S.δ n)).continuous (S.anti n) (S.hε n)

theorem fixed (u v : D.Velocity) :
    Tendsto (fun n => ⟪v,S.op n u⟫) atTop (𝓝 ⟪v,u⟫) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨r,hr,h⟩ := D.schur_weak u v hη
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hr)] with n hn
  rw [dist_eq_norm]
  exact h (F.phi_smooth _).continuous (S.anti n) (S.hε n)
    (fun x _ => (S.shift n x).trans hn) ((S.size n).trans (le_of_lt hn)) (S.inside n)

theorem op_weak (v : D.Velocity) {u : D.Velocity} {w : ℕ → D.Velocity}
    (hw : Tendsto w atTop (𝓝 u)) :
    Tendsto (fun n => ⟪v,S.op n (w n)⟫) atTop (𝓝 ⟪v,u⟫) := by
  have hs : Tendsto (fun n => ⟪v,S.op n (w n - u)⟫) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => ‖v‖ * (Real.sqrt (8 ^ d) * ‖w n - u‖))
    · intro n
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (D.schurOperator_norm _ (F.phi_smooth _).continuous (S.anti n) (S.hε n))
        (norm_nonneg v))
    · simpa only [mul_zero] using (((tendsto_iff_norm_sub_tendsto_zero.mp hw).const_mul
        (Real.sqrt (8 ^ d))).const_mul ‖v‖)
  simpa only [map_sub,inner_sub_right,sub_add_cancel,zero_add] using hs.add (S.fixed u v)

end Approx

end InwardFlow

end NavierStokes.Domain
