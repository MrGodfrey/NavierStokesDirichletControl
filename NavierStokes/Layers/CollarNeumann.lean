module

public import NavierStokes.Layers.CollarProjection

/-! # A smooth harmonic gradient with prescribed outward normal trace -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {q : Point d → ℝ} {y : Point d}

def seedWeight : T.Weight ℝ where
  val := T.tube.indicator fun z => -T.primitive (T.depth z)
  smooth z hz := by
    apply (T.primitive_smooth.contDiffAt.comp z (T.depth_smooth hz)).neg.congr_of_eventuallyEq
    exact (T.isOpen_tube.eventually_mem hz).mono fun _ hw => indicator_of_mem hw _
  zero z hz := by
    by_cases h : z ∈ T.tube
    · have he := T.primitive_vanish (lt_of_not_ge (fun h' => hz (T.to_core h h')))
      rw [indicator_of_mem h,he.self_of_nhds,neg_zero]
    exact indicator_of_notMem h _

def seed (q : Point d → ℝ) := T.seedWeight.pull q

theorem seed_smooth (hq : ContDiffOn ℝ ∞ q (closure D.carrier)) :
    ContDiff ℝ ∞ (T.seed q) := T.seedWeight.pull_smooth hq

theorem seed_normal (hq : ContDiffOn ℝ ∞ q (closure D.carrier))
    (hy : y ∈ frontier D.carrier) :
    ⟪D.normal y,gradient (T.seed q) y⟫ = q y := by
  have hx := T.wall_subset hy
  have ht := T.depth_smooth hx
  have hm : T.primitive ∘ T.depth =ᶠ[𝓝 y] T.depth := by
    have h : T.primitive =ᶠ[𝓝 (T.depth y)] id := by rw [T.depth_wall hy]; exact T.primitive_near
    exact ht.continuousAt.eventually h
  have he : T.seed q =ᶠ[𝓝 y] fun z => (q ∘ T.foot) z * (-T.depth z) := by
    filter_upwards [T.isOpen_tube.eventually_mem hx,hm] with z hz hs
    rw [Function.comp_apply] at hs
    simp only [seed,Weight.pull,seedWeight,indicator_of_mem hz,smul_eq_mul,hs,Function.comp_apply]
  have hf := (hq.comp T.foot_smoothOn T.foot_closure).contDiffAt (T.isOpen_tube.mem_nhds hx)
  rw [real_inner_comm,inner_gradient_left,he.fderiv_eq,
    fderiv_fun_mul (hf.differentiableAt (by simp))
      (show DifferentiableAt ℝ (fun z => -T.depth z) y from
        (ht.differentiableAt (by simp)).neg),
    fderiv_fun_neg,T.depth_wall hy,Function.comp_apply,T.foot_wall hy]
  simp [T.depth_deriv hx,T.inward_wall hy,inner_neg_left,
    D.normal_unit hy]

variable [NeZero d]

def harmonic (q : Point d → ℝ) := D.harmonicPart (T.seed q)

def repair (q : Point d → ℝ) := D.lerayVelocity (gradient (T.seed q))

theorem harmonic_smooth (hq : ContDiffOn ℝ ∞ q (closure D.carrier)) :
    ContDiffOn ℝ ∞ (T.harmonic q) (closure D.carrier) :=
  D.harmonicPart_smooth (T.seed_smooth hq)

theorem harmonic_mean (hq : ContDiffOn ℝ ∞ q (closure D.carrier)) :
    (∫ x, T.harmonic q x ∂D.bulk) = 0 := D.harmonicPart_mean (T.seed_smooth hq)

theorem harmonic_gradient (hq : ContDiffOn ℝ ∞ q (closure D.carrier)) (hy : y ∈ closure D.carrier) :
    gradientWithin (T.harmonic q) (closure D.carrier) y = T.repair q y :=
  D.harmonicPart_gradient (T.seed_smooth hq) hy

omit [NeZero d] in
theorem seed_gradient_smooth (hq : ContDiffOn ℝ ∞ q (closure D.carrier)) :
    ContDiff ℝ ∞ (gradient (T.seed q)) :=
  (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp
    ((T.seed_smooth hq).fderiv_right (by simp))

theorem repair_solenoidal (hq : ContDiffOn ℝ ∞ q (closure D.carrier))
    (hz : (∫ x, q x ∂D.surface) = 0) :
    D.SmoothSolenoidal (T.repair q) := by
  apply D.leray_zero_flux (T.seed_gradient_smooth hq)
  exact (integral_congr_ae (D.ae_boundary.mono fun _ hy => T.seed_normal hq hy)).trans hz

theorem repair_normal (hq : ContDiffOn ℝ ∞ q (closure D.carrier)) (hy : y ∈ frontier D.carrier) :
    ⟪D.normal y,T.repair q y⟫ = q y := by
  rw [repair,lerayVelocity,Pi.sub_apply,inner_sub_right,T.seed_normal hq hy,
    D.neumannGradient_wall (D.leray_all (T.seed_gradient_smooth hq).contDiffOn) hy,sub_zero]

end NavierStokes.Domain.TubeWidth
