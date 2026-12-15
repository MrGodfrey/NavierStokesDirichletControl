module

public import NavierStokes.Stress.SignTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both signs and exact normalization of planar wave moments -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

theorem jetMoment_scale (a b : ℝ) (v : Point d) (u : D.WallJetSpace 1) :
    D.jetMoment (a • v) (b • u) = a * b^2 * D.jetMoment v u := by
  rw [jetMoment,jetMoment,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [real_inner_smul_right,map_smul,ContinuousMap.smul_apply,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  ring

theorem jetMoment_add_const (v : Point d) (u : D.WallJetSpace 1) (c : ℝ) :
    D.jetMoment v (u + D.wallJets 1 (fun _ => c)) = D.jetMoment v u := by
  rw [jetMoment,jetMoment,map_add,D.jetGradient_const,add_zero]

variable (P : Domain 2) {Q : Set (Point 2)}

def verticalMoment (H : 𝓓(P.region, ℝ)) : ℝ :=
  ∫ x, meanForce (P.waveVelocity (axis 0) H) x 1 ∂P.bulk

theorem verticalMoment_eq (H : 𝓓(P.region, ℝ)) :
    (Area.surfaceScale 2 : ℝ) * P.verticalMoment H =
      -(1/4) * P.jetMoment (axis 1) (P.wallTest 1 (P.waveSource (axis 0) H)) := by
  have h := P.jetMoment_wave (axis 1) (axis 0) H 0
  rw [P.jetMoment_add_const] at h
  simpa [verticalMoment,axis,EuclideanSpace.inner_single_right] using h

theorem verticalMoment_scale (H : 𝓓(P.region, ℝ)) (a : ℝ) :
    P.verticalMoment (a • H) = a^2 * P.verticalMoment H := by
  apply mul_left_cancel₀ (NNReal.coe_pos.mpr (Area.surfaceScale_pos 2)).ne'
  rw [P.verticalMoment_eq,mul_left_comm (Area.surfaceScale 2 : ℝ) (a^2),P.verticalMoment_eq,
    map_smul,map_smul]
  have h := P.jetMoment_scale 1 a (axis 1) (P.wallTest 1 (P.waveSource (axis 0) H))
  rw [one_smul] at h
  rw [h]
  ring

theorem signed_verticalMoment (hQ : P.IsInteriorControl Q) {a : ℝ} (ha : a ≠ 0) :
    ∃ H : 𝓓(P.region, ℝ), tsupport H ⊆ Q ∧ 0 < a * P.verticalMoment H := by
  obtain ⟨g,hg,hz,hp⟩ := P.planar_sign_trace (neg_ne_zero.mpr ha)
  have hu : P.wallJets 1 g ∈ (P.waveWall Q (axis 0) 1).topologicalClosure := by
    rw [P.planar_wall_closure hQ]
    exact ⟨P.wallJets_mem hg.contDiffOn _,(P.normalConstraint_apply _ _ hg.contDiffOn).trans hz⟩
  obtain ⟨_,h,⟨H,hH,c,rfl⟩⟩ := mem_closure_iff.mp hu _
    (isOpen_lt continuous_const (P.jetMoment_continuous (-a • axis 1))) hp
  refine ⟨H,hH,?_⟩
  change 0 < P.jetMoment (-a • axis 1) _ at h
  rw [P.jetMoment_add_const] at h
  have he := P.jetMoment_scale (-a) 1 (axis 1) (P.wallTest 1 (P.waveSource (axis 0) H))
  rw [one_smul] at he
  rw [he] at h
  apply pos_of_mul_pos_right _ (NNReal.coe_pos.mpr (Area.surfaceScale_pos 2)).le
  rw [mul_left_comm,P.verticalMoment_eq]
  linarith

theorem prescribed_verticalMoment (hQ : P.IsInteriorControl Q) (a : ℝ) :
    ∃ H : 𝓓(P.region, ℝ), tsupport H ⊆ Q ∧ P.verticalMoment H = a := by
  by_cases ha : a = 0
  · exact ⟨0,by simp,by simpa [ha] using P.verticalMoment_scale 0 0⟩
  obtain ⟨H,hH,hp⟩ := P.signed_verticalMoment hQ ha
  have hn : P.verticalMoment H ≠ 0 := right_ne_zero_of_mul hp.ne'
  have hr : 0 < a / P.verticalMoment H := by
    rw [show a / P.verticalMoment H = a * P.verticalMoment H / (P.verticalMoment H)^2
      from by field_simp]
    exact div_pos hp (sq_pos_of_ne_zero hn)
  let b := Real.sqrt (a / P.verticalMoment H)
  refine ⟨b • H,(tsupport_smul_subset_right (fun _ => b) H).trans hH,?_⟩
  rw [P.verticalMoment_scale,show b^2 = _ from Real.sq_sqrt hr.le,div_mul_cancel₀ _ hn]

theorem planar_sign_fields (hQ : P.IsInteriorControl Q) :
    ∃ Hp Hm : 𝓓(P.region, ℝ), tsupport Hp ⊆ Q ∧ tsupport Hm ⊆ Q ∧
      P.verticalMoment Hp = 1 ∧ P.verticalMoment Hm = -1 := by
  obtain ⟨H,hH,he⟩ := P.prescribed_verticalMoment hQ 1
  obtain ⟨G,hG,hg⟩ := P.prescribed_verticalMoment hQ (-1)
  exact ⟨H,G,hH,hG,he,hg⟩

end NavierStokes.Domain
