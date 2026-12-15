module

public import NavierStokes.Spaces.Surface
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local one-sided smoothing kernels

A regular defining function gives arbitrarily short translations taking a
whole closed patch into the open domain. Compactness then gives room for
a smooth kernel centred at the translation vector.
-/

@[expose] public section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff RealInnerProductSpace Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x : Point d}

theorem inward_translation (hx : x ∈ closure D.carrier) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → ∃ c : Point d, ‖c‖ < δ ∧
      ∀ y ∈ closure D.carrier ∩ closedBall x r, y-c ∈ D.carrier := by
  by_cases h : x ∈ D.carrier
  · obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (D.isOpen.mem_nhds h)
    exact ⟨r,hr,fun δ hδ => ⟨0, by simpa, fun y hy => by simpa using hb hy.2⟩⟩
  have hx' : x ∈ frontier D.carrier := ⟨hx, by rwa [D.isOpen.interior_eq]⟩
  obtain ⟨U,ρ,ho,hU,hs,hD,hb⟩ := D.charts x hx'
  obtain ⟨_,hg,_⟩ := hb x ⟨hU,hx'⟩
  have hp := norm_pos_iff.mpr hg
  have hF := (hs.contDiffAt (ho.mem_nhds hU)).hasStrictFDerivAt_fderiv (by simp)
  obtain ⟨A,B,hA,ha,hB,hb',H⟩ := mem_nhds_prod_iff'.mp (hF.isLittleO.bound (half_pos hp))
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp ((ho.inter (hA.inter hB)).mem_nhds
    (show x ∈ U ∩ (A ∩ B) from ⟨hU,ha,hb'⟩))
  refine ⟨r/2,half_pos hr,?_⟩
  intro δ hδ
  obtain ⟨t,ht,ht'⟩ := exists_between (div_pos (lt_min hδ (half_pos hr)) hp)
  have hm := lt_min_iff.mp ((lt_div_iff₀ hp).mp ht')
  let c := t • gradient ρ x
  have hc : ‖c‖ = t * ‖gradient ρ x‖ := by rw [show c = t • gradient ρ x from rfl, norm_smul,
    Real.norm_of_nonneg ht.le]
  refine ⟨c,hc.trans_lt hm.1,?_⟩
  intro y hy
  have hy' := hrU (closedBall_subset_ball (half_lt_self hr) hy.2)
  have hz : y-c ∈ U ∩ (A ∩ B) := by
    apply hrU
    rw [mem_ball]
    have hd := dist_triangle (y-c) y x
    rw [dist_eq_norm (y-c) y, sub_right_comm y c y, sub_self, zero_sub, norm_neg, hc] at hd
    linarith only [hd, mem_closedBall.mp hy.2, hm.2]
  have hyρ : ρ y ≤ 0 := by
    by_cases h' : y ∈ D.carrier
    · exact ((hD y hy'.1).mp h').le
    · exact (hb y ⟨hy'.1,hy.1,by rwa [D.isOpen.interior_eq]⟩).1.le
  apply (hD _ hz.1).mpr
  have he : ‖ρ (y-c) - ρ y - fderiv ℝ ρ x (y-c-y)‖ ≤
      ‖gradient ρ x‖ / 2 * ‖y-c-y‖ :=
    H (show (y-c,y) ∈ A ×ˢ B from ⟨hz.2.1,hy'.2.2⟩)
  rw [sub_right_comm y c y, sub_self, zero_sub, norm_neg, hc, map_neg,
    ← toDual_gradient, toDual_apply_apply, show c = t • gradient ρ x from rfl,
    real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs] at he
  linarith only [(abs_le.mp he).2, hyρ, mul_pos ht (sq_pos_of_pos hp)]

/-- A nonnegative smooth kernel, not necessarily radial about the origin. -/
structure Kernel (d : ℕ) where
  weight : Point d → ℝ
  smooth : ContDiff ℝ ∞ weight
  compact : HasCompactSupport weight
  nonneg : ∀ x, 0 ≤ weight x
  mass : ∫ x, weight x = 1

/-- In this open patch the convolution uses only interior values. -/
def Inward (D : Domain d) (U : Set (Point d)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : Kernel d, tsupport k.weight ⊆ ball 0 δ ∧
    ∀ y ∈ D.carrier ∩ U, ∀ z ∈ tsupport k.weight, y-z ∈ D.carrier

theorem exists_inward [NeZero d] (hx : x ∈ closure D.carrier) :
    ∃ U : Set (Point d), IsOpen U ∧ x ∈ U ∧ D.Inward U := by
  obtain ⟨r,hr,H⟩ := inward_translation hx
  refine ⟨ball x r, isOpen_ball,mem_ball_self hr,?_⟩
  intro δ hδ
  obtain ⟨c,hc,h⟩ := H δ hδ
  let K := closure D.carrier ∩ closedBall x r
  have hK : IsCompact K := D.compact_closure.inter_right isClosed_closedBall
  have hK' : IsCompact ((fun y => y-c) '' K) := hK.image (continuous_id.sub continuous_const)
  obtain ⟨ε,hε,hb⟩ := hK'.exists_cthickening_subset_open D.isOpen (image_subset_iff.mpr h)
  let a := min ε ((δ - ‖c‖)/2)
  have ha : 0 < a := lt_min hε (half_pos (sub_pos.mpr hc))
  let b : ContDiffBump c := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  refine ⟨⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,
    b.nonneg_normed,b.integral_normed⟩,?_,?_⟩
  · intro z hz
    change z ∈ tsupport (b.normed volume) at hz
    rw [b.tsupport_normed_eq,mem_closedBall] at hz
    change dist z c ≤ a at hz
    rw [mem_ball,dist_zero_right]
    linarith only [norm_le_norm_sub_add z c, dist_eq_norm z c, hz, hc,
      min_le_right ε ((δ-‖c‖)/2)]
  · intro y hy z hz
    change z ∈ tsupport (b.normed volume) at hz
    rw [b.tsupport_normed_eq,mem_closedBall] at hz
    have hyK : y ∈ K := ⟨subset_closure hy.1,ball_subset_closedBall hy.2⟩
    apply hb
    have hm : y-c ∈ (fun w => w-c) '' K := ⟨y,hyK,rfl⟩
    refine mem_cthickening_of_dist_le (y-z) (y-c) ε _ hm ?_
    rw [dist_sub_left]
    exact hz.trans (min_le_left _ _)

end NavierStokes.Domain
