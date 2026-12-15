module

public import NavierStokes.Stress.WallEnergy
public import NavierStokes.Stress.RigidAxis
import Mathlib.Tactic.Ring

/-!
# Finite positive cone of the physical moments in dimension three

All inputs are scalar tests supported in the chosen control region. The
amplitudes solve the normalized Neumann problem with source -∂₃H. The
cone and bounded right inverse use the volume moments without any area
normalization.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Stress.External.Rigid

open Domain

variable (D : Domain 3) {Q : Set (Point 3)}

theorem field_rigid (p : Point 3) : D.RigidTest (field p) := by
  refine ⟨contDiffOn_const.add ((contDiffOn_const (c := p 2)).smul turn.contDiff.contDiffOn),?_⟩
  intro x _ v w
  rw [(field_deriv p x).fderiv]
  change ⟪v,p 2 • (w 0 • axis 1 - w 1 • axis 0)⟫ +
    ⟪w,p 2 • (v 0 • axis 1 - v 1 • axis 0)⟫ = 0
  simp only [real_inner_smul_right,inner_sub_right,Potential.inner_axis]
  ring

theorem moment_integrable (A : Point 3 → Point 3) (ha : ContinuousOn A (closure D.carrier))
    (p : Point 3) : Integrable (fun x => ⟪A x,field p x⟫) D.bulk :=
  integrable_on_support D.compact_closure
    ((ae_restrict_mem D.isOpen.measurableSet).mono fun _ hx => subset_closure hx)
    (ha.inner (𝕜 := ℝ) (field p).continuous.continuousOn)

def physicalMoment (A : Point 3 → Point 3) (ha : ContinuousOn A (closure D.carrier)) :
    StrongDual ℝ (Point 3) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ∫ x, ⟪A x,field p x⟫ ∂D.bulk
    map_add' := by
      intro p q
      simp_rw [field_add,inner_add_right]
      exact integral_add (moment_integrable D A ha p) (moment_integrable D A ha q)
    map_smul' := by
      intro a p
      simp only [field_smul,real_inner_smul_right,integral_const_mul,RingHom.id_apply,smul_eq_mul] }

def scalarMoment (H : 𝓓(D.region, ℝ)) : StrongDual ℝ (Point 3) :=
  physicalMoment D _ (D.waveForce_compact (axis 2) H).1.continuous.continuousOn

theorem scalarMoment_apply (H : 𝓓(D.region, ℝ)) (p : Point 3) :
    scalarMoment D H p =
      ∫ x, ⟪Domain.meanForce (D.waveVelocity (axis 2) H) x,field p x⟫ ∂D.bulk := by
  change (∫ x, ⟪D.carrier.indicator (Domain.meanForce (D.waveVelocity (axis 2) H)) x,
    field p x⟫ ∂D.bulk) = _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [indicator_of_mem hx]

theorem scalarMoment_wall (H : 𝓓(D.region, ℝ)) (p : Point 3) :
    (Area.surfaceScale 3 : ℝ) * scalarMoment D H p =
      D.wallEnergy (field p) (D.neumannWall (D.testScalar (D.waveSource (axis 2) H))) := by
  rw [scalarMoment_apply,D.wallEnergy_wave _ (field_rigid D p)]

def leadingMoment (H : 𝓓(D.region, ℝ)) : momentSpace D field :=
  ⟨scalarMoment D H,by
    intro p hp
    apply mul_left_cancel₀ (NNReal.coe_pos.mpr (Area.surfaceScale_pos 3)).ne'
    rw [scalarMoment_wall,mul_zero,wallEnergy]
    suffices he : ∀ᵐ x ∂D.surface, ⟪D.normal x,field p x⟫ = 0 by
      apply mul_eq_zero_of_right
      apply integral_eq_zero_of_ae
      filter_upwards [he] with x hx
      simp [hx]
    exact D.ae_boundary.mono fun y hy => hp ⟨y,hy⟩⟩

theorem negative_source (hQ : D.IsInteriorControl Q) (p : Point 3)
    (hn : p ∉ tangentMotions D field) :
    ∃ H : D.waveControls Q, (leadingMoment D H.val).val p < 0 := by
  obtain ⟨x,hp,hv⟩ := positive_vertical (field p)
    (fun y => (field_deriv p y).differentiableAt) (height_independent p) (positive_point p hn)
  obtain ⟨V,ho,hx,hi⟩ := exists_inward (D := D) (frontier_subset_closure x.property)
  have hg : ContinuousOn (fun y => ⟪D.normal y,field p y⟫) (frontier D.carrier) :=
    D.normal_continuousOn.inner (𝕜 := ℝ) (field p).continuous.continuousOn
  have h3 : ContinuousOn (fun y => D.normal y 2) (frontier D.carrier) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn D.normal_continuousOn
  have he : ∀ᶠ y in 𝓝[frontier D.carrier] x.val, 0 < ⟪D.normal y,field p y⟫ ∧
      D.normal y 2 ≠ 0 :=
    ((hg _ x.property).eventually (lt_mem_nhds hp)).and
      ((h3 _ x.property).eventually (isOpen_ne.mem_nhds hv))
  obtain ⟨W,hw,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨P,hP,hc,_,hu⟩ := Graph.patch_at x.property (inter_mem hw (ho.mem_nhds hx))
    (fun y hy => (hs ⟨hy.1.1,hy.2⟩).2)
  obtain ⟨f,hf,hN,hcl,hneg⟩ := P.negative_trace hQ hc hP ho hi
    (fun q hq => (hu q hq).2) (normalSpeed D (field p))
    (fun q hq => (hs ⟨(hu q hq).1,(P.graph q).property⟩).1)
  have hE : D.wallEnergy (field p) (D.neumannWall (D.ambient (NavierStokes.Potential.lap f))) < 0 := by
    rw [D.wallEnergy_lap _ hf hN,← area_integral]
    exact hneg
  obtain ⟨_,h,⟨H,hH,rfl⟩⟩ := mem_closure_iff.mp hcl _
    (isOpen_lt (D.wallEnergy_continuous (field p)) continuous_const) hE
  refine ⟨⟨H,hH⟩,?_⟩
  change D.wallEnergy (field p) _ < 0 at h
  rw [← scalarMoment_wall] at h
  exact neg_of_mul_neg_right h (NNReal.coe_pos.mpr (Area.surfaceScale_pos 3)).le

theorem scalarcone (hQ : D.IsInteriorControl Q) :
    ∃ s : Finset (D.waveControls Q),
      let F := synthesis (fun i : ↥s => leadingMoment D i.val.val)
      (∀ x : momentSpace D field, ∃ a : ↥s → ℝ, (∀ i, 0 ≤ a i) ∧ F a = x) ∧
      (∃ R : momentSpace D field →L[ℝ] (↥s → ℝ), ∀ x, F (R x) = x) ∧
      (∃ c : ↥s → ℝ, F c = 0 ∧ ∀ i, 1 ≤ c i) :=
  finite_moment_data (momentSpace D field) (tangentMotions D field)
    (fun m => m.property) (fun H : D.waveControls Q => leadingMoment D H.val)
    (negative_source D hQ)

end NavierStokes.Stress.External.Rigid
