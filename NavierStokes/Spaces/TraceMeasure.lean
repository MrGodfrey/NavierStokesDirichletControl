module

public import NavierStokes.Spaces.Flatten
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-!
# Measure comparisons for a boundary chart

Use Hausdorff measure on the tangent plane. The cylinder has product
Haar measure, which is a finite multiple of full-dimensional Hausdorff
measure. The proof only needs one-sided inequalities.
-/

@[expose] public section

open Set MeasureTheory MeasureTheory.Measure Submodule
open scoped RealInnerProductSpace NNReal ENNReal

namespace NavierStokes.Domain

noncomputable section

/-- Lipschitz images between spaces of equal dimension have bounded
volume distortion for any pair of additive Haar measures. -/
private theorem haar_image {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X) (ν : Measure Y)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hd : Module.finrank ℝ X = Module.finrank ℝ Y)
    {G : X → Y} {W : Set X} {k : ℝ≥0} (hl : LipschitzOnWith k G W) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ S ⊆ W, ν (G '' S) ≤ C * μ S := by
  let a := addHaarScalarFactor ν (hausdorffMeasure (Module.finrank ℝ Y))
  let b := addHaarScalarFactor (hausdorffMeasure (Module.finrank ℝ X)) μ
  have hx : (hausdorffMeasure (Module.finrank ℝ X) : Measure X) = (b : ℝ≥0∞) • μ := by
    exact isAddLeftInvariant_eq_smul _ _
  have hy : ν = (a : ℝ≥0∞) • hausdorffMeasure (Module.finrank ℝ Y) :=
    isAddLeftInvariant_eq_smul _ _
  let n := (Module.finrank ℝ X : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨a * ((k : ℝ≥0∞)^n * b), ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hn ENNReal.coe_ne_top)
      ENNReal.coe_lt_top), ?_⟩
  intro S hs
  rw [hy, smul_apply, smul_eq_mul, ← hd, mul_assoc, mul_assoc]
  have h := (hl.mono hs).hausdorffMeasure_image_le hn
  unfold n at h
  rw [hx, smul_apply, smul_eq_mul] at h
  exact mul_le_mul_right h _

namespace WallBox

variable {d : ℕ} {D : Domain d} (B : D.WallBox)

def tangent : Submodule ℝ (Point d) := (ℝ ∙ D.normal B.x)ᗮ

abbrev area : Measure B.tangent := hausdorffMeasure (Module.finrank ℝ B.tangent)

def diskSet : Set B.tangent := Metric.closedBall 0 B.r

def slab : Set (B.tangent × ℝ) := B.diskSet ×ˢ Ioc 0 B.r

def lift (p : B.tangent × ℝ) : Point d := B.chart.e.symm (p.1.val + (-p.2) • D.normal B.x)

def base (w : B.tangent) : Point d := B.chart.e.symm w

theorem lift_zero (w : B.tangent) : B.lift (w,0) = B.base w := by simp [lift, base]

theorem tangent_eq (w : B.tangent) : ⟪D.normal B.x, w.val⟫ = 0 :=
  mem_orthogonal_singleton_iff_inner_right.mp w.property

theorem slab_slice {w : B.tangent} (hw : w ∈ B.diskSet) {t : ℝ} (ht : t ∈ Icc 0 B.r) :
    w.val + (-t) • D.normal B.x ∈ B.chart.e.target ∧ (B.lift (w,t) ∈ D.carrier ↔ 0 < t) := by
  have hw' : ‖w.val‖ ≤ B.r := by simpa [diskSet] using hw
  have h := B.slice hw' (B.tangent_eq w) (show |-t| ≤ B.r by
    rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2)
  exact ⟨h.1, h.2.1.trans neg_lt_zero⟩

theorem disk_maps : MapsTo (fun w : B.tangent => w.val) B.diskSet B.chart.e.target := by
  intro w hw
  simpa using (B.slab_slice hw (left_mem_Icc.mpr B.positive.le)).1

theorem base_lipschitz : LipschitzOnWith 2 B.base B.diskSet := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  exact B.chart.lip_inv.dist_le_mul _ (B.disk_maps hu) _ (B.disk_maps hv)

theorem continuousOn_lift : ContinuousOn B.lift B.slab := by
  apply B.chart.e.continuousOn_invFun.comp
    ((continuous_subtype_val.comp continuous_fst).add
      (continuous_snd.neg.smul continuous_const)).continuousOn
  exact fun p hp => (B.slab_slice hp.1 (Ioc_subset_Icc_self hp.2)).1

variable [NeZero d]

theorem dim_tangent : Module.finrank ℝ B.tangent = d-1 := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  let _ : Fact (Module.finrank ℝ (Point d) = (d-1)+1) :=
    ⟨by rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel hd]⟩
  exact finrank_orthogonal_span_singleton
    (show D.normal B.x ≠ 0 from norm_ne_zero_iff.mp ((D.normal_unit B.onWall).trans_ne one_ne_zero))

theorem surface_compare :
    ∃ C : ℝ≥0∞, C < ∞ ∧ D.surface.restrict B.patch ≤ C • (B.area.restrict B.diskSet).map B.base := by
  let a : ℝ≥0∞ := if d = 3 then ENNReal.ofReal (Real.pi/4) else 1
  let n := (Module.finrank ℝ B.tangent : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hdim : (d : ℝ) - 1 = n := by
    unfold n
    rw [B.dim_tangent, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)), Nat.cast_one]
  have ha : a < ∞ := by
    unfold a
    split
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.one_lt_top
  refine ⟨a * ((2 : ℝ≥0) : ℝ≥0∞)^n, ENNReal.mul_lt_top ha
    (ENNReal.rpow_lt_top_of_nonneg hn ENNReal.coe_ne_top), ?_⟩
  apply Measure.le_iff.mpr
  intro S hS
  have hm : MeasurableSet B.diskSet := Metric.isClosed_closedBall.measurableSet
  rw [Measure.restrict_apply hS, surface, smul_apply,
    Measure.restrict_apply (hS.inter B.isOpen_patch.measurableSet), hdim, smul_eq_mul,
    smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable
      (B.base_lipschitz.continuousOn.aemeasurable hm) hS, Measure.restrict_apply' hm, mul_assoc]
  apply mul_le_mul_right
  refine (measure_mono ?_).trans ((B.base_lipschitz.mono inter_subset_right).hausdorffMeasure_image_le hn)
  intro y hy
  obtain ⟨h, hz⟩ := B.disk ⟨hy.1.2, hy.2⟩
  let w : B.tangent := ⟨B.chart.e y, mem_orthogonal_singleton_iff_inner_right.mpr hz⟩
  have he : B.base w = y := B.chart.e.left_inv hy.1.2.1
  have hw : w ∈ B.diskSet := by
    rw [diskSet, Metric.mem_closedBall, dist_zero_right]
    exact h.le
  exact ⟨w, ⟨show B.base w ∈ S from he.symm ▸ hy.1.1, hw⟩, he⟩

/-- Decode the flat cylinder by projection onto the tangent plane and
the negative normal coordinate. -/
def coords (y : Point d) : B.tangent × ℝ :=
  (B.tangent.orthogonalProjectionOnto y, -⟪D.normal B.x, y⟫)

omit [NeZero d] in
theorem coords_lift {p : B.tangent × ℝ} (hp : p ∈ B.slab) :
    B.coords (B.chart.e (B.lift p)) = p := by
  have h := (B.slab_slice hp.1 (Ioc_subset_Icc_self hp.2)).1
  have hn : B.tangent.orthogonalProjectionOnto (D.normal B.x) = 0 :=
    orthogonalProjectionOnto_orthogonal_apply_eq_zero (mem_span_singleton_self _)
  rw [lift, B.chart.e.right_inv h, coords, map_add, map_smul,
    orthogonalProjectionOnto_mem_subspace_eq_self, hn, smul_zero, add_zero,
    inner_add_right, B.tangent_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
    D.normal_unit B.onWall, one_pow, mul_one, zero_add, neg_neg]

theorem bulk_compare :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ((B.area.restrict B.diskSet).prod (volume.restrict (Ioc 0 B.r))).map B.lift ≤ C • D.bulk := by
  have hd : Module.finrank ℝ (Point d) = Module.finrank ℝ (B.tangent × ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, B.dim_tangent,
      Module.finrank_self, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))]
  let M := B.tangent.orthogonalProjectionOnto.prod (-(innerSL ℝ (D.normal B.x)))
  have hg := M.lipschitzWith.comp_lipschitzOnWith B.chart.lip
  obtain ⟨C,hC,H⟩ := haar_image volume (B.area.prod volume) hd hg
  refine ⟨C, hC, ?_⟩
  rw [Measure.prod_restrict]
  apply Measure.le_iff.mpr
  intro S hS
  have hm : MeasurableSet B.slab := Metric.isClosed_closedBall.measurableSet.prod measurableSet_Ioc
  change ((B.area.prod volume).restrict B.slab).map B.lift S ≤ _
  rw [Measure.map_apply_of_aemeasurable (B.continuousOn_lift.aemeasurable hm) hS,
    Measure.restrict_apply' hm, smul_apply, smul_eq_mul, bulk, Measure.restrict_apply hS]
  refine (measure_mono ?_).trans ((H (((S ∩ D.carrier) ∩ B.chart.e.source))
    inter_subset_right).trans (mul_le_mul_right (measure_mono inter_subset_left) _))
  intro p hp
  have h := B.slab_slice hp.2.1 (Ioc_subset_Icc_self hp.2.2)
  exact ⟨B.lift p, ⟨⟨hp.1, h.2.mpr hp.2.2.1⟩, B.chart.e.map_target h.1⟩, B.coords_lift hp.2⟩

end WallBox
end
end NavierStokes.Domain
