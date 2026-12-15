module

public import NavierStokes.Spaces.Surface
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-!
# Smooth flattening of the wall

At x the chart subtracts x and adjusts only the normal component.
It has identity derivative at x. By shrinking its source we can use
the same Lipschitz constant 2 in both directions in every chart.
-/

@[expose] public section

open Set Filter InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace NavierStokes.Domain

variable {d : ℕ} {x : Point d} {D : Domain d}

/-- A smooth change of variables between open sets. Both Lipschitz
bounds are for all pairs in the sets, with no convexity requirement. -/
structure FlatChart (D : Domain d) (x : Point d) where
  e : OpenPartialHomeomorph (Point d) (Point d)
  center : x ∈ e.source
  origin : e x = 0
  derivative : HasFDerivAt e (ContinuousLinearMap.id ℝ _) x
  smooth : ContDiffOn ℝ ∞ e e.source
  smooth_inv : ContDiffOn ℝ ∞ e.symm e.target
  lip : LipschitzOnWith 2 e e.source
  lip_inv : LipschitzOnWith 2 e.symm e.target
  inside : ∀ y ∈ e.source, y ∈ D.carrier ↔ ⟪D.normal x, e y⟫ < 0
  wall : ∀ y ∈ e.source, y ∈ frontier D.carrier ↔ ⟪D.normal x, e y⟫ = 0

private theorem two_bounds {a b c : ℝ} (h : c ≤ 1/2 * b)
    (h₁ : a - b ≤ c) (h₂ : b - a ≤ c) :
    a ≤ 2 * b ∧ b ≤ 2 * a := by
  constructor <;> linarith

private theorem local_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {F : E → E}
    (hf : HasStrictFDerivAt F (ContinuousLinearMap.id ℝ _) x) :
    ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ z ∈ W,
      dist (F y) (F z) ≤ 2 * dist y z ∧ dist y z ≤ 2 * dist (F y) (F z) := by
  obtain ⟨A, ha, B, hb, H⟩ := mem_nhds_prod_iff.mp (hf.isLittleO.bound
    (show (0 : ℝ) < 1/2 by norm_num))
  refine ⟨A ∩ B, inter_mem ha hb, ?_⟩
  intro y hy z hz
  have h : ‖F y - F z - (y-z)‖ ≤ 1/2 * ‖y-z‖ :=
    H (show (y,z) ∈ A ×ˢ B from ⟨hy.1, hz.2⟩)
  have h₁ := norm_sub_norm_le (F y - F z) (y-z)
  have h₂ := norm_sub_norm_le (y-z) (F y - F z)
  rw [norm_sub_rev (y-z) (F y-F z)] at h₂
  rw [dist_eq_norm, dist_eq_norm]
  exact two_bounds h h₁ h₂

private theorem local_change {U : Set (Point d)} (hu : IsOpen U) (hx : x ∈ U)
    {F : Point d → Point d} (hs : ContDiffOn ℝ ∞ F U)
    (hf : HasFDerivAt F (ContinuousLinearMap.id ℝ _) x) :
    ∃ e : OpenPartialHomeomorph (Point d) (Point d), ⇑e = F ∧ x ∈ e.source ∧
      e.source ⊆ U ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      LipschitzOnWith 2 e e.source ∧ LipschitzOnWith 2 e.symm e.target := by
  let A := ContinuousLinearEquiv.refl ℝ (Point d)
  have hA : HasFDerivAt F (A : Point d →L[ℝ] Point d) x := hf
  have hx' := hs.contDiffAt (hu.mem_nhds hx)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let g := hx'.toOpenPartialHomeomorph F hA hn
  have hg : x ∈ g.source := hx'.mem_toOpenPartialHomeomorph_source hA hn
  have hI : (fderiv ℝ F x).IsInvertible := ⟨A, hA.fderiv.symm⟩
  obtain ⟨W, hw, hl⟩ := local_comparison (hx'.hasStrictFDerivAt hf hn)
  have hV : U ∩ W ∩ {y | (fderiv ℝ F y).IsInvertible} ∈ 𝓝 x :=
    inter_mem (inter_mem (hu.mem_nhds hx) hw)
      ((hx'.continuousAt_fderiv hn).eventually hI.eventually_nhds)
  obtain ⟨V, hv, ho, h⟩ := mem_nhds_iff.mp hV
  let e := g.restrOpen V ho
  have sub : e.source ⊆ U ∩ W ∩ {y | (fderiv ℝ F y).IsInvertible} :=
    fun _ hy => hv hy.2
  have lip (a b : Point d) (ha : a ∈ e.source) (hb : b ∈ e.source) :
      dist (e a) (e b) ≤ 2 * dist a b ∧ dist a b ≤ 2 * dist (e a) (e b) :=
    hl a (sub ha).1.2 b (sub hb).1.2
  refine ⟨e, rfl, ⟨hg,h⟩, fun _ hy => (sub hy).1.1, hs.mono (fun _ hy => (sub hy).1.1),
    ?_, LipschitzOnWith.of_dist_le_mul ?_, LipschitzOnWith.of_dist_le_mul ?_⟩
  · intro y hy
    have H := sub (e.map_target hy)
    have hF : ContDiffAt ℝ ∞ e (e.symm y) := hs.contDiffAt (hu.mem_nhds H.1.1)
    obtain ⟨B,hB⟩ := H.2
    have hB' : HasFDerivAt e (B : Point d →L[ℝ] Point d) (e.symm y) := by
      rw [hB]
      exact (hF.differentiableAt hn).hasFDerivAt
    exact (e.contDiffAt_symm hy hB' hF).contDiffWithinAt
  · exact fun a ha b hb => by simpa using (lip a b ha hb).1
  · intro a ha b hb
    simpa only [e.right_inv ha, e.right_inv hb, NNReal.coe_ofNat] using
      (lip _ _ (e.map_target ha) (e.map_target hb)).2

/-- At a regular zero of a defining function, the zero level is exactly
the wall. Without regularity a zero might lie outside the closure. -/
private theorem defining_zero {U : Set (Point d)} {ρ : Point d → ℝ}
    (hu : IsOpen U) (hx : x ∈ U)
    (inside : ∀ y ∈ U, y ∈ D.carrier ↔ ρ y < 0)
    (hz : ρ x = 0) (hd : fderiv ℝ ρ x ≠ 0) : x ∈ frontier D.carrier := by
  rw [D.isOpen.frontier_eq]
  refine ⟨?_, fun hi => (inside x hx |>.mp hi).ne hz⟩
  by_contra h
  have hm : IsLocalMin ρ x := by
    filter_upwards [hu.mem_nhds hx, isClosed_closure.isOpen_compl.mem_nhds h] with y hy hy'
    rw [hz]
    exact le_of_not_gt fun hneg => hy' (subset_closure ((inside y hy).mpr hneg))
  exact hd hm.fderiv_eq_zero

theorem flatChart_exists (hx : x ∈ frontier D.carrier) : Nonempty (D.FlatChart x) := by
  obtain ⟨U, ρ, ho, hu, hs, hi, hb⟩ := D.charts x hx
  obtain ⟨hz, hg, hn⟩ := hb x ⟨hu, hx⟩
  let A := fderiv ℝ ρ x
  let v := (‖gradient ρ x‖^2)⁻¹ • gradient ρ x
  have hpos := norm_pos_iff.mpr hg
  have hAv : A v = 1 := by
    unfold A v
    rw [← toDual_gradient, toDual_apply_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
  have hA : fderiv ℝ ρ x ≠ 0 := by
    intro he
    have hzero : A v = 0 := by rw [show A = 0 from he]; rfl
    exact one_ne_zero (hAv.symm.trans hzero)
  have hx' := hs.contDiffAt (ho.mem_nhds hu)
  have hnz : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hV : U ∩ {y | fderiv ℝ ρ y ≠ 0} ∈ 𝓝 x :=
    inter_mem (ho.mem_nhds hu) ((hx'.continuousAt_fderiv hnz).preimage_mem_nhds
      (isOpen_ne.mem_nhds hA))
  obtain ⟨V, hv, hVo, hxV⟩ := mem_nhds_iff.mp hV
  let F := fun y => y - x + (ρ y - A (y - x)) • v
  have hF : ContDiffOn ℝ ∞ F U := by
    have h : ContDiffOn ℝ ∞ (fun y => y - x) U := contDiffOn_id.sub contDiffOn_const
    exact h.add ((hs.sub (A.contDiff.comp_contDiffOn h)).smul contDiffOn_const)
  have hder : HasFDerivAt F (ContinuousLinearMap.id ℝ _) x := by
    have ha : HasFDerivAt (fun y => y-x) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const x
    have hA' : HasFDerivAt (fun y => A (y-x)) A x :=
      A.hasFDerivAt.comp x ha
    have hzero : HasFDerivAt (fun y => ρ y - A (y-x)) (0 : Point d →L[ℝ] ℝ) x := by
      have H := (hx'.differentiableAt hnz).hasFDerivAt.sub hA'
      rw [show fderiv ℝ ρ x = A from rfl, sub_self] at H
      exact H
    have H := ha.add (hzero.smul_const v)
    simpa only [ContinuousLinearMap.zero_smulRight, add_zero] using! H
  obtain ⟨e, he, he₀, heV, h₁, h₂, l₁, l₂⟩ :=
    local_change hVo hxV (hF.mono (fun _ hy => (hv hy).1)) hder
  have proj (y) : ⟪D.normal x, e y⟫ = ‖gradient ρ x‖⁻¹ * ρ y := by
    have eq : A (F y) = ρ y := by
      unfold F
      rw [map_add, map_smul, hAv, smul_eq_mul, mul_one, add_sub_cancel]
    rw [he, hn, real_inner_smul_left, ← toDual_apply_apply, toDual_gradient]
    exact congrArg (fun t => ‖gradient ρ x‖⁻¹ * t) eq
  refine ⟨⟨e, he₀, by simp [he, F, hz], he.symm ▸ hder, h₁, h₂, l₁, l₂, ?_, ?_⟩⟩
  · intro y hy
    rw [hi y (hv (heV hy)).1, proj, inv_mul_lt_iff₀ hpos, mul_zero]
  · intro y hy
    obtain ⟨hyU, hd⟩ := hv (heV hy)
    rw [proj, mul_eq_zero, or_iff_right (inv_pos.mpr hpos).ne']
    exact ⟨fun h => (hb y ⟨hyU,h⟩).1, fun h => defining_zero ho hyU hi h hd⟩

/-- A smaller patch with enough room for normal segments of length r
on both sides, including over the edge of the base disk. -/
structure WallBox (D : Domain d) where
  x : Point d
  onWall : x ∈ frontier D.carrier
  chart : D.FlatChart x
  r : ℝ
  positive : 0 < r
  room : Metric.closedBall 0 (2*r) ⊆ chart.e.target

namespace WallBox

variable (B : D.WallBox)

noncomputable def patch : Set (Point d) := B.chart.e.source ∩ B.chart.e ⁻¹' Metric.ball 0 B.r

theorem isOpen_patch : IsOpen B.patch :=
  B.chart.e.isOpen_inter_preimage Metric.isOpen_ball

theorem center_mem : B.x ∈ B.patch :=
  ⟨B.chart.center, by simp [Metric.mem_ball, B.chart.origin, B.positive]⟩

theorem disk {y : Point d} (hy : y ∈ B.patch ∩ frontier D.carrier) :
    ‖B.chart.e y‖ < B.r ∧ ⟪D.normal B.x, B.chart.e y⟫ = 0 :=
  ⟨by simpa [Metric.mem_ball] using hy.1.2, (B.chart.wall y hy.1.1).mp hy.2⟩

/-- The coordinate t increases in the outward direction. -/
theorem slice {w : Point d} {t : ℝ} (hw : ‖w‖ ≤ B.r) (htan : ⟪D.normal B.x, w⟫ = 0)
    (ht : |t| ≤ B.r) :
    let z := w + t • D.normal B.x
    z ∈ B.chart.e.target ∧ (B.chart.e.symm z ∈ D.carrier ↔ t < 0) ∧
      (B.chart.e.symm z ∈ frontier D.carrier ↔ t = 0) := by
  let z := w + t • D.normal B.x
  have hz : z ∈ B.chart.e.target := by
    apply B.room
    rw [Metric.mem_closedBall, dist_zero_right, two_mul]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, D.normal_unit B.onWall, mul_one]
    exact add_le_add hw ht
  have he : ⟪D.normal B.x, z⟫ = t := by
    rw [show z = w + t • D.normal B.x from rfl, inner_add_right, htan, real_inner_smul_right,
      real_inner_self_eq_norm_sq, D.normal_unit B.onWall, one_pow, mul_one, zero_add]
  have hy := B.chart.e.map_target hz
  exact ⟨hz, by rw [B.chart.inside _ hy, B.chart.e.right_inv hz, he],
    by rw [B.chart.wall _ hy, B.chart.e.right_inv hz, he]⟩

end WallBox

theorem wallBox_exists (hx : x ∈ frontier D.carrier) :
    ∃ B : D.WallBox, B.x = x := by
  obtain ⟨e⟩ := flatChart_exists hx
  have h : (0 : Point d) ∈ e.e.target := e.origin ▸ e.e.map_source e.center
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp e.e.open_target _ h
  exact ⟨⟨x, hx, e, ε/4, by linarith, (Metric.closedBall_subset_ball
    (by linarith : 2 * (ε / 4) < ε)).trans hsub⟩, rfl⟩

theorem finite_wall_boxes (D : Domain d) :
    ∃ T : Finset D.WallBox, frontier D.carrier ⊆ ⋃ B ∈ T, B.patch := by
  apply D.compact_boundary.elim_finite_subcover WallBox.patch WallBox.isOpen_patch
  intro x hx
  obtain ⟨B, rfl⟩ := wallBox_exists hx
  exact mem_iUnion.mpr ⟨B, B.center_mem⟩

end NavierStokes.Domain
