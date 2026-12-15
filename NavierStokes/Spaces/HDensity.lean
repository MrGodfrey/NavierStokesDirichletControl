module

public import NavierStokes.Spaces.HPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Density of compactly supported solenoidal test fields in H

The zero extension is distributionally solenoidal by ambient testing.
Deforming this field inward and smoothing preserves the divergence equation
exactly. Small errors against each fixed bulk test suffice for strong density
by the orthogonal complement theorem. No simple connectivity is needed.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {u v : D.Velocity}

theorem pushVelocity_bound (u : D.Velocity) {Φ : Point d → Point d}
    (hΦ : ContDiff ℝ ∞ Φ) {C : ℝ}
    (h : ∀ x, ‖fderiv ℝ Φ x - ContinuousLinearMap.id ℝ _‖ ≤ C) :
    ‖D.pushVelocity u hΦ - u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (D.pushVelocity u hΦ) u,D.pushVelocity_ae u hΦ] with x hx hx'
  rw [hx,Pi.sub_apply,hx']
  exact ((fderiv ℝ Φ x - ContinuousLinearMap.id ℝ _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))

theorem schur_push_mem [NeZero d] (hu : u ∈ D.H) {Φ : Point d → Point d}
    (hΦ : ContDiff ℝ ∞ Φ) (ha : AntilipschitzWith 2 Φ)
    {ε : ℝ} (hε : 0 < ε)
    (hs : Φ '' closure D.carrier + tsupport (standardKernel d hε).weight ⊆ D.carrier) :
    D.schurCLM hΦ.continuous ha hε (D.pushVelocity u hΦ) ∈ D.smoothSolenoidal := by
  let k := standardKernel d hε
  refine D.smoothPush_mem_smoothSolenoidal hu hΦ k.smooth k.compact
    ((D.smoothPush_support u hΦ k.compact).trans hs) ?_
  refine (D.schurOperator_ae _ hΦ.continuous ha hε).trans ?_
  exact ae_of_all _ fun y => (D.smoothPush_eq u (D.pushVelocity_ae u hΦ) k.weight y).symm

theorem InwardFlow.small_shift (F : D.InwardFlow) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, dist (F.phi δ x) x < r := by
  obtain ⟨C,hC,h⟩ := F.displacement_bound
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hr hC))] with δ hd hδ
  intro x
  apply (h δ x).trans_lt
  rw [abs_of_pos (show 0 < δ from hd)]
  exact (lt_div_iff₀ hC).mp hδ

theorem InwardFlow.small_deriv (F : D.InwardFlow) (u v : D.Velocity)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖v‖ * (Real.sqrt (8 ^ d) * ‖D.pushVelocity u (F.phi_smooth δ) - u‖) < η := by
  obtain ⟨C,_,h⟩ := F.deriv_bound
  have hc : Continuous (fun δ : ℝ => ‖v‖ * (Real.sqrt (8 ^ d) * (|δ| * C * ‖u‖))) :=
    continuous_const.mul (continuous_const.mul
      ((continuous_abs.mul continuous_const).mul continuous_const))
  have hp : ‖v‖ * (Real.sqrt (8 ^ d) * (|(0 : ℝ)| * C * ‖u‖)) < η := by simpa
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually
    (gt_mem_nhds hp))] with δ hδ
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pushVelocity_bound u (F.phi_smooth δ) (h δ))
      (Real.sqrt_nonneg _)) (norm_nonneg _)) hδ

variable [NeZero d]

/-- Approximation in the action on one arbitrary L² test. -/
theorem smoothSolenoidal_test_exists (hu : u ∈ D.H) (v : D.Velocity)
    {η : ℝ} (hη : 0 < η) :
    ∃ w ∈ D.smoothSolenoidal, ‖⟪v,w⟫ - ⟪v,u⟫‖ < η := by
  obtain ⟨F⟩ := D.inwardFlow_exists
  obtain ⟨r,hr,h⟩ := D.schur_weak u v (half_pos hη)
  obtain ⟨δ,ha,⟨b,hb,hb'⟩,hs,hd⟩ := (F.eventually_antilipschitz.and
    (F.eventually_thickening.and ((F.small_shift hr).and (F.small_deriv u v (half_pos hη))))).exists
  have hΦ := F.phi_smooth δ
  have hε : 0 < min b r := lt_min hb hr
  have ht : F.phi δ '' closure D.carrier + tsupport (standardKernel d hε).weight ⊆ D.carrier := by
    rw [standardKernel_support]
    intro y hy
    obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_add.mp hy
    apply hb'
    apply Metric.mem_cthickening_of_dist_le _ _ _ _ hx
    rw [add_comm,dist_add_self_left]
    rw [mem_closedBall,dist_zero_right] at hz
    exact hz.trans (min_le_left _ _)
  let T := D.schurCLM hΦ.continuous ha hε
  let U := D.pushVelocity u hΦ
  refine ⟨T U,schur_push_mem hu hΦ ha hε ht,?_⟩
  have h₁ : ‖⟪v,T u⟫ - ⟪v,u⟫‖ < η/2 :=
    h hΦ.continuous ha hε (fun x _ => hs x) (min_le_right _ _) ht
  have h₂ : ‖⟪v,T U⟫ - ⟪v,T u⟫‖ < η/2 := by
    rw [← inner_sub_right,← map_sub]
    exact (norm_inner_le_norm _ _).trans_lt ((mul_le_mul_of_nonneg_left
      (D.schurOperator_norm (U-u) hΦ.continuous ha hε) (norm_nonneg v)).trans_lt hd)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add h₂ h₁).trans_eq (add_halves η))

theorem H_subset_closure_smoothSolenoidal (D : Domain d) :
    D.H ⊆ closure (D.smoothSolenoidal : Set D.Velocity) := by
  intro u hu
  change u ∈ D.smoothSolenoidal.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  by_contra hn
  obtain ⟨w,hw,h⟩ := smoothSolenoidal_test_exists hu v (norm_pos_iff.mpr hn)
  rw [(Submodule.mem_orthogonal' _ _).mp hv w hw,zero_sub,norm_neg] at h
  exact lt_irrefl _ h

theorem closure_smoothSolenoidal_eq_H (D : Domain d) :
    closure (D.smoothSolenoidal : Set D.Velocity) = D.H :=
  Set.Subset.antisymm D.smoothSolenoidal_closure_subset_H D.H_subset_closure_smoothSolenoidal

theorem H_subset_closure_V (D : Domain d) : D.H ⊆ closure D.V :=
  D.H_subset_closure_smoothSolenoidal.trans (closure_mono D.smoothSolenoidal_subset_V)

theorem closure_V_eq_H (D : Domain d) : closure D.V = D.H :=
  Set.Subset.antisymm D.closure_V_subset_H D.H_subset_closure_V

theorem H_subset_L2Gamma (D : Domain d) (Γ : Set (Point d)) : D.H ⊆ D.L2Gamma Γ :=
  D.H_subset_closure_V.trans (closure_mono
    ((D.V_subset_VNormal Γ).trans (D.VNormal_subset_VGamma Γ)))

end NavierStokes.Domain
