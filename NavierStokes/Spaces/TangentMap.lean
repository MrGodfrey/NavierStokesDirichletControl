module

public import NavierStokes.Spaces.TangentRadius
public import NavierStokes.Spaces.AreaMetric
public import NavierStokes.Spaces.Density
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Controlled changes of variables for the tangential lifting

Absorb the small parameter in the radius. The fixed wall and the global
Lipschitz estimate keep every sampled point in the same open set.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace NavierStokes.Domain

noncomputable section

variable {d : ℕ} {D : Domain d}

structure TangentRadius (D : Domain d) where
  r : Point d → ℝ
  smooth : ContDiff ℝ ∞ r
  compact : HasCompactSupport r
  lip : LipschitzWith (1/2) r
  ε : ℝ
  pos : 0 < ε
  zero : ∀ x ∈ frontier D.carrier, r x = 0
  deriv : ∀ x ∈ frontier D.carrier, ∀ v, fderiv ℝ r x v = ε * ⟪D.normal x,v⟫

theorem tangentRadius_exists (D : Domain d) : Nonempty D.TangentRadius := by
  obtain ⟨ρ,hs,hc,hb⟩ := D.radius_exists
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  let a := max C 1
  have ha : 0 < a := lt_max_of_lt_right one_pos
  let ε := (1/2 : ℝ) / a
  have hp : 0 < ε := by unfold ε; positivity
  refine ⟨⟨ε • ρ,contDiff_const.smul hs,hc.smul_left,?_,ε,hp,?_,?_⟩⟩
  · apply lipschitzWith_of_nnNorm_fderiv_le ((hs.differentiable (by simp)).const_smul ε)
    intro x
    rw [← NNReal.coe_le_coe,coe_nnNorm,fderiv_const_smul (hs.differentiable (by simp) x),
      norm_smul, Real.norm_eq_abs,abs_of_pos hp]
    apply (mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left C 1)) hp.le).trans
    change ε * a ≤ _
    simp [ε,ha.ne']
  · intro x hx
    simp [(hb x hx).1]
  · intro x hx v
    rw [fderiv_const_smul (hs.differentiable (by simp) x)]
    simp [(hb x hx).2]

namespace TangentRadius

variable (R : D.TangentRadius)

def phi (y x : Point d) := x + R.r x • y

theorem smooth_phi (y : Point d) : ContDiff ℝ ∞ (R.phi y) :=
  contDiff_id.add (R.smooth.smul contDiff_const)

theorem continuous_phi : Continuous (fun p : Point d × Point d => R.phi p.2 p.1) :=
  continuous_fst.add ((R.smooth.continuous.comp continuous_fst).smul continuous_snd)

theorem inverse_dist {y : Point d} (hy : ‖y‖ ≤ 1) (x z : Point d) :
    dist x z ≤ 2 * dist (R.phi y x) (R.phi y z) := by
  have h : ‖(R.r x - R.r z) • y‖ ≤ 1/2 * dist x z := by
    rw [norm_smul]
    apply (mul_le_of_le_one_right (norm_nonneg _) hy).trans
    simpa only [← dist_eq_norm,NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_one]
      using R.lip.dist_le_mul x z
  have h₁ := norm_sub_le (R.phi y x - R.phi y z) ((R.r x - R.r z) • y)
  rw [show R.phi y x - R.phi y z - (R.r x - R.r z) • y = x-z by
      unfold phi; rw [sub_smul]; abel,← dist_eq_norm,← dist_eq_norm] at h₁
  linarith

theorem mapsTo {y : Point d} (hy : ‖y‖ ≤ 1) : MapsTo (R.phi y) D.carrier D.carrier := by
  intro x hx
  let S := closedBall x |R.r x|
  have hc : IsPreconnected S := (convex_closedBall x _).isPreconnected
  have hsub : S ⊆ D.carrier ∪ (closure D.carrier)ᶜ := by
    intro z hz
    by_contra hn
    simp only [mem_union,mem_compl_iff,not_or,not_not] at hn
    have hw : z ∈ frontier D.carrier := ⟨hn.2,fun h => hn.1 (interior_subset h)⟩
    have h := R.lip.dist_le_mul x z
    rw [R.zero z hw,Real.dist_eq,sub_zero,dist_comm x z] at h
    norm_num at h
    have hne : z ≠ x := fun he => hn.1 (he.symm ▸ hx)
    have hd : dist z x ≤ |R.r x| := hz
    linarith [dist_pos.mpr hne]
  have hs : S ⊆ D.carrier := hc.subset_left_of_subset_union D.isOpen
    isClosed_closure.isOpen_compl (disjoint_left.mpr fun _ h h' => h' (subset_closure h))
    hsub ⟨x,mem_closedBall_self (abs_nonneg _),hx⟩
  apply hs
  rw [show S = closedBall x |R.r x| from rfl,mem_closedBall,phi,dist_eq_norm,
    add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hy

theorem map_le {y : Point d} (hy : ‖y‖ ≤ 1) :
    Measure.map (R.phi y) D.bulk ≤ (2 : ℝ≥0∞)^d • D.bulk := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply (R.smooth_phi y).continuous.measurable hs,smul_apply]
  unfold bulk
  rw [Measure.restrict_apply' D.isOpen.measurableSet,Measure.restrict_apply' D.isOpen.measurableSet]
  let t := R.phi y ⁻¹' s ∩ D.carrier
  have hi : InjOn (R.phi y) t := by
    intro x _ z _ he
    have h := R.inverse_dist hy x z
    rw [he,dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  have h := Area.image_le_of_dist (F := id) d 2 hi (fun x _ z _ => by
    simpa using R.inverse_dist hy x z)
  rw [image_id, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,ENNReal.coe_ofNat] at h
  apply h.trans
  have hsub : R.phi y '' t ⊆ s ∩ D.carrier := image_subset_iff.mpr fun x hx =>
    ⟨hx.1,R.mapsTo hy hx.2⟩
  exact mul_le_mul_right (measure_mono hsub) _

theorem integral_sq {y : Point d} (hy : ‖y‖ ≤ 1) {f : Point d → ℝ} (hf : Continuous f) :
    (∫ x, (f (R.phi y x))^2 ∂D.bulk) ≤ (2:ℝ)^d * ∫ x, (f x)^2 ∂D.bulk := by
  have : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  have hc : Continuous (fun x => (f x)^2) := hf.pow 2
  have hi := (D.continuous_mem_bulk hc).integrable (by norm_num)
  have hm := (R.smooth_phi y).continuous.measurable
  rw [← integral_map hm.aemeasurable hc.aestronglyMeasurable]
  apply (integral_mono_measure (R.map_le hy) (Eventually.of_forall fun x => sq_nonneg _)
    (hi.smul_measure (by simp))).trans
  simp [integral_smul_measure]

end TangentRadius
end
end NavierStokes.Domain
