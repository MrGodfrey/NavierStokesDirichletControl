module

public import NavierStokes.Layers.CollarFlux
public import NavierStokes.Potential.MotionLeray

/-! # Neumann projection with zero total flux -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d) {F : Point d → Point d}

theorem divergenceData_zero_flux (hf : ContDiff ℝ ∞ F)
    (hz : (∫ x, ⟪D.normal x,F x⟫ ∂D.surface) = 0) :
    D.scalarMass (D.divergenceData F) = 0 := by
  rw [Piola.gauss D hf] at hz
  have hm := (mul_eq_zero.mp hz).resolve_left (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')
  rw [D.scalarMass_eq,integral_congr_ae (D.divergenceData_ae hf.contDiffOn),← hm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [D.divWithin_eq F hx,Piola.div_coords (hf.differentiable (by simp) x)]

theorem leray_zero_flux (hf : ContDiff ℝ ∞ F)
    (hz : (∫ x, ⟪D.normal x,F x⟫ ∂D.surface) = 0) :
    D.SmoothSolenoidal (D.lerayVelocity F) := by
  have ha := D.leray_all hf.contDiffOn
  have hg := D.neumannGradient_smooth ha
  refine ⟨hf.contDiffOn.sub hg,?_⟩
  intro x hx
  have he : ⇑(D.centered (D.divergenceData F)) =ᵐ[D.bulk] D.divWithin F := by
    rw [D.centered_eq (D.divergenceData_zero_flux hf hz)]
    exact D.divergenceData_ae hf.contDiffOn
  let A := D.neumannGradient (D.divergenceData F)
  have hd (i : Fin d) := (contDiff_euclidean.mp hf i).differentiable (by simp) x
  have hb (i : Fin d) : DifferentiableAt ℝ (fun y => A y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ (closure_diff_at hg hx)
  change ∑ i, fderiv ℝ ((fun y => F y i) - (fun y => A y i)) x (axis i) = 0
  simp_rw [fun i => fderiv_sub (hd i) (hb i),sub_apply]
  rw [Finset.sum_sub_distrib,← D.divWithin_eq F hx]
  exact sub_eq_zero.mpr
    (D.neumannGradient_div ha (D.divWithin_smooth hf.contDiffOn).continuousOn he hx).symm

variable {p : Point d → ℝ}

def harmonicPart (p : Point d → ℝ) (x : Point d) :=
  p x - D.lerayPressure (gradient p) x - (∫ z, p z ∂D.bulk) / volume.real D.carrier

theorem harmonicPart_smooth (hp : ContDiff ℝ ∞ p) :
    ContDiffOn ℝ ∞ (D.harmonicPart p) (closure D.carrier) := by
  have hg : ContDiff ℝ ∞ (gradient p) :=
    (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp (hp.fderiv_right (by simp))
  have hs : ContDiffOn ℝ ∞ (D.lerayPressure (gradient p)) (closure D.carrier) :=
    (D.leray_all hg.contDiffOn).highRep_smoothOn.1.congr (D.lerayPressure_eq _)
  exact (hp.contDiffOn.sub hs).sub contDiffOn_const

theorem harmonicPart_mean (hp : ContDiff ℝ ∞ p) :
    (∫ x, D.harmonicPart p x ∂D.bulk) = 0 := by
  have hg : ContDiff ℝ ∞ (gradient p) :=
    (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp (hp.fderiv_right (by simp))
  have hs : ContDiffOn ℝ ∞ (D.lerayPressure (gradient p)) (closure D.carrier) :=
    (D.leray_all hg.contDiffOn).highRep_smoothOn.1.congr (D.lerayPressure_eq _)
  have hi : Integrable p D.bulk := (D.continuous_mem_bulk hp.continuous).integrable (by norm_num)
  have hj : Integrable (D.lerayPressure (gradient p)) D.bulk := integrable_on_support
    D.compact_closure ((ae_restrict_mem D.isOpen.measurableSet).mono fun _ hx =>
      subset_closure hx) hs.continuousOn
  unfold harmonicPart
  have hk : Integrable (fun z => p z - D.lerayPressure (gradient p) z) D.bulk := hi.sub hj
  rw [integral_sub hk (integrable_const _),integral_sub hi hj,
    D.lerayPressure_mean hg.contDiffOn,sub_zero,bulk,setIntegral_const,smul_eq_mul,
    mul_div_cancel₀ _ D.volume_real_pos.ne',sub_self]

theorem harmonicPart_gradient (hp : ContDiff ℝ ∞ p) {x : Point d}
    (hx : x ∈ closure D.carrier) :
    gradientWithin (D.harmonicPart p) (closure D.carrier) x = D.lerayVelocity (gradient p) x := by
  have hg : ContDiff ℝ ∞ (gradient p) :=
    (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp (hp.fderiv_right (by simp))
  have hs : ContDiffOn ℝ ∞ (D.lerayPressure (gradient p)) (closure D.carrier) :=
    (D.leray_all hg.contDiffOn).highRep_smoothOn.1.congr (D.lerayPressure_eq _)
  have hu := D.uniqueDiffOn_closure _ hx
  have hd := ((hp.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt.sub
    (hs.differentiableOn (by simp) _ hx).hasFDerivWithinAt).sub_const
    ((∫ z, p z ∂D.bulk) / volume.real D.carrier)
  rw [D.lerayVelocity_eq _ hx,gradientWithin]
  change (InnerProductSpace.toDual ℝ (Point d)).symm (fderivWithin ℝ
    (fun z => (p - D.lerayPressure (gradient p)) z -
      (∫ z, p z ∂D.bulk) / volume.real D.carrier) (closure D.carrier) x) = _
  rw [hd.fderivWithin hu,map_sub]
  rfl

end NavierStokes.Domain
