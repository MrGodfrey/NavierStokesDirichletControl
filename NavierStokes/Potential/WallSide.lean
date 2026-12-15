module

public import NavierStokes.Potential.WallTangency
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Preservation of the side of the wall

The normal component in flat coordinates vanishes on the hyperplane.
A bound on its derivative gives a bound proportional to the distance
to that hyperplane, uniform throughout a smaller coordinate ball.
-/

@[expose] public section

open Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.WallBox

variable {d : ℕ} {D : Domain d} (B : D.WallBox) {X : Point d → Point d}

private theorem preserved_sign {s t a C : ℝ} (hC : |t| * C < 1) (ha : |a| ≤ C * |s|) :
    s + t * a < 0 ↔ s < 0 := by
  have h : |t * a| ≤ (|t| * C) * |s| := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hlt := h.trans_lt (mul_lt_of_lt_one_left (abs_pos.mpr hs.ne) hC)
    rw [abs_of_neg hs] at hlt
    exact iff_of_true (by linarith only [le_abs_self (t*a), hlt]) hs
  · simp only [abs_zero, mul_zero, abs_nonpos_iff] at h
    simp only [h, zero_add]
  · have hlt := h.trans_lt (mul_lt_of_lt_one_left (abs_pos.mpr hs.ne') hC)
    rw [abs_of_pos hs] at hlt
    exact iff_of_false (by linarith only [neg_le_abs (t*a), hlt]) hs.not_gt

theorem normal_control (hs : ContDiff ℝ ∞ X)
    (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y, X y⟫ = 0) :
    ∃ C : ℝ, ∀ y ∈ B.patch,
      |⟪D.normal B.x, fderiv ℝ B.chart.e y (X y)⟫| ≤ C * |⟪D.normal B.x, B.chart.e y⟫| := by
  let n := D.normal B.x
  let c := B.chart.toWallChart B.onWall
  let f := fun z => ⟪n, c.pushed X (B.chart.e.symm z)⟫
  let K := closedBall (0 : Point d) (2 * B.r)
  have hf (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ f z := by
    have ht' := B.room hz
    have hi := B.chart.smooth_inv.contDiffAt (B.chart.e.open_target.mem_nhds ht')
    exact contDiffAt_const.inner ℝ ((c.pushed_smooth hs (B.chart.e.map_target ht')).comp z hi)
  have hdf : ContinuousOn (fderiv ℝ f) K :=
    fun z hz => ((hf z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Point d) (2 * B.r)).exists_bound_of_continuousOn hdf
  refine ⟨C, fun y hy => ?_⟩
  let w := B.chart.e y
  let z := w - ⟪n,w⟫ • n
  have hn : ‖n‖ = 1 := D.normal_unit B.onWall
  have hw : ‖w‖ ≤ B.r := (mem_ball_zero_iff.mp hy.2).le
  have hj : |⟪n,w⟫| ≤ ‖w‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [hn, one_mul])
  have hwK : w ∈ K := mem_closedBall_zero_iff.mpr (by linarith only [hw, B.positive])
  have hzK : z ∈ K := by
    rw [show K = closedBall (0 : Point d) (2 * B.r) from rfl, mem_closedBall_zero_iff]
    refine (norm_sub_le w _).trans ?_
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, two_mul]
    exact add_le_add hw (hj.trans hw)
  have hz : ⟪n,z⟫ = 0 := by
    unfold z
    rw [inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]
  have hm := B.chart.e.map_target (B.room hzK)
  have hwall := (B.chart.wall _ hm).mpr (by rw [B.chart.e.right_inv (B.room hzK)]; exact hz)
  have hzero : f z = 0 := B.chart.tangent hm hwall (ht _ hwall)
  have he := (convex_closedBall (0 : Point d) (2 * B.r)).norm_image_sub_le_of_norm_fderiv_le
    (fun q hq => (hf q hq).differentiableAt (by simp)) hC hzK hwK
  rw [hzero, sub_zero, Real.norm_eq_abs, show w - z = ⟪n,w⟫ • n from sub_sub_cancel _ _,
    norm_smul, hn, mul_one, Real.norm_eq_abs] at he
  have hw' : f w = ⟪n, fderiv ℝ B.chart.e y (X y)⟫ := by
    unfold f w
    rw [B.chart.e.left_inv hy.1]
    rfl
  rw [hw'] at he
  exact he

theorem eventually_side (hs : ContDiff ℝ ∞ X)
    (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y, X y⟫ = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ B.patch,
      ∀ z ∈ B.chart.e.source,
      B.chart.e z = B.chart.e y + t • fderiv ℝ B.chart.e y (X y) →
      (z ∈ D.carrier ↔ y ∈ D.carrier) := by
  obtain ⟨C,hC⟩ := B.normal_control hs ht
  have hc : Continuous (fun t : ℝ => |t| * C) := continuous_id.abs.mul continuous_const
  have h : |(0:ℝ)| * C < 1 := by simp
  filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds h)] with t ht y hy z hz he
  rw [B.chart.inside _ hz, B.chart.inside _ hy.1, he, inner_add_right, real_inner_smul_right]
  exact preserved_sign ht (hC y hy)

end NavierStokes.Domain.WallBox
