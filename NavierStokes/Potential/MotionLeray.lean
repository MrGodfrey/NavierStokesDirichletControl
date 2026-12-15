module

public import NavierStokes.Potential.MotionDivergence
public import NavierStokes.Potential.SynthesisSlip

/-! # Neumann projection of a smooth field vanishing on the wall -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)
  {F : Point d → Point d} {G : ℝ → Point d → Point d} {x : Point d}

/-- Zero extension of the pressure outside the closed domain.
The extension fixes the time support as a function-valued curve. -/
def lerayPressure (F : Point d → Point d) :=
  (closure D.carrier).indicator (D.neumannPotential (D.divergenceData F))

def lerayVelocity (F : Point d → Point d) :=
  F - D.neumannGradient (D.divergenceData F)

theorem lerayPressure_eq (F : Point d → Point d) :
    EqOn (D.lerayPressure F) (D.neumannPotential (D.divergenceData F)) (closure D.carrier) :=
  fun _ hx => indicator_of_mem hx _

theorem lerayPressure_joint
    (h : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ closure D.carrier)) :
    D.ScalarFamily (fun t => D.lerayPressure (G t)) := by
  have hs (t : ℝ) : ContDiffOn ℝ ∞ (G t) (closure D.carrier) :=
    h.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨mem_univ _,hx⟩
  exact (D.neumann_joint (D.divWithin_joint h) (fun t => D.divergenceData_ae (hs t))).congr
    fun p hp => D.lerayPressure_eq _ hp.2

theorem lerayVelocity_eq (F : Point d → Point d) (hx : x ∈ closure D.carrier) :
    D.lerayVelocity F x = F x - gradientWithin (D.lerayPressure F) (closure D.carrier) x := by
  rw [gradientWithin,fderivWithin_congr' (D.lerayPressure_eq F) hx]
  rfl

theorem lerayVelocity_joint
    (h : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ closure D.carrier)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => D.lerayVelocity (G t)))
      (univ ×ˢ closure D.carrier) := by
  have hq := ReturnMotion.spatial_diff_smooth (D.lerayPressure_joint h).smooth
  apply (h.sub ((InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp_contDiffOn hq)).congr
  exact fun p hp => D.lerayVelocity_eq _ hp.2

theorem leray_all (h : ContDiffOn ℝ ∞ F (closure D.carrier)) :
    D.HasAllGrad (D.neumann (D.divergenceData F)).val.fst :=
  D.neumann_all_on (D.divWithin_smooth h) (D.divergenceData_ae h)

theorem lerayPressure_mean (h : ContDiffOn ℝ ∞ F (closure D.carrier)) :
    (∫ x, D.lerayPressure F x ∂D.bulk) = 0 := by
  have he : D.lerayPressure F =ᵐ[D.bulk] (D.neumann (D.divergenceData F)).val.fst := by
    refine EventuallyEq.trans ?_ (D.leray_all h).highRep_smoothOn.2
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact D.lerayPressure_eq F (subset_closure hx)
  rw [integral_congr_ae he,← scalarMass_eq,neumann_mass]

theorem lerayPressure_zero (h : ContDiffOn ℝ ∞ F (closure D.carrier))
    (hz : ∀ x ∈ D.carrier, ∑ i, fderiv ℝ (fun y => F y i) x (axis i) = 0) :
    D.lerayPressure F = 0 := by
  have he := highRep_eq (D := D) isOpen_univ
    (continuousOn_const (c := (0:ℝ))) ((Lp.coeFn_zero ℝ 2 D.bulk).symm.mono fun _ hx _ => hx)
  funext x
  by_cases hx : x ∈ closure D.carrier
  · rw [D.lerayPressure_eq F hx,neumannPotential,D.divergenceData_zero h hz,map_zero]
    exact he ⟨hx,mem_univ _⟩
  · exact indicator_of_notMem hx _

theorem lerayVelocity_id (h : ContDiffOn ℝ ∞ F (closure D.carrier))
    (hz : ∀ x ∈ D.carrier, ∑ i, fderiv ℝ (fun y => F y i) x (axis i) = 0) :
    EqOn (D.lerayVelocity F) F (closure D.carrier) := by
  intro x hx
  rw [D.lerayVelocity_eq F hx,D.lerayPressure_zero h hz]
  simp [gradientWithin]

theorem lerayVelocity_solenoidal (h : ContDiffOn ℝ ∞ F (closure D.carrier))
    (hz : EqOn F 0 (frontier D.carrier)) : D.SmoothSolenoidal (D.lerayVelocity F) := by
  have ha := D.leray_all h
  have hg := D.neumannGradient_smooth ha
  refine ⟨h.sub hg,?_⟩
  intro x hx
  have he : ⇑(D.centered (D.divergenceData F)) =ᵐ[D.bulk] D.divWithin F := by
    rw [D.centered_eq (D.divergenceData_mass h hz)]
    exact D.divergenceData_ae h
  let A := D.neumannGradient (D.divergenceData F)
  have hd (i : Fin d) : DifferentiableAt ℝ (fun y => F y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ (closure_diff_at h hx)
  have hb (i : Fin d) : DifferentiableAt ℝ (fun y => A y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ (closure_diff_at hg hx)
  change ∑ i, fderiv ℝ ((fun y => F y i) - (fun y => A y i)) x (axis i) = 0
  simp_rw [fun i => fderiv_sub (hd i) (hb i),sub_apply]
  rw [Finset.sum_sub_distrib,← D.divWithin_eq F hx]
  exact sub_eq_zero.mpr (D.neumannGradient_div ha (D.divWithin_smooth h).continuousOn he hx).symm

theorem lerayPressure_normal (h : ContDiffOn ℝ ∞ F (closure D.carrier))
    (hx : x ∈ frontier D.carrier) :
    fderivWithin ℝ (D.lerayPressure F) (closure D.carrier) x (D.normal x) = 0 := by
  rw [fderivWithin_congr' (D.lerayPressure_eq F) (frontier_subset_closure hx),
    ← inner_gradientWithin_left,real_inner_comm]
  exact D.neumannGradient_wall (D.leray_all h) hx

theorem lerayVelocity_wall (h : ContDiffOn ℝ ∞ F (closure D.carrier))
    (hz : EqOn F 0 (frontier D.carrier)) (hx : x ∈ frontier D.carrier) (i : Fin d) :
    D.lerayVelocity F x i = -D.wallDiff i (D.lerayPressure F) x := by
  rw [D.lerayVelocity_eq F (frontier_subset_closure hx),hz hx,Pi.zero_apply,zero_sub,
    wallDiff,wallAxis,D.normalExtension_eq hx,map_sub,map_smul,D.lerayPressure_normal h hx,
    smul_zero,sub_zero,← inner_gradientWithin_left]
  simp [axis,EuclideanSpace.inner_single_right,-inner_gradientWithin_left]

end NavierStokes.Domain
