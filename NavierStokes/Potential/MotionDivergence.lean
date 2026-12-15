module

public import NavierStokes.Potential.MotionInverse
public import NavierStokes.Potential.MotionNeumannWall
public import NavierStokes.Stress.Transport

/-! # Smooth divergence data and the compatibility condition for Neumann projection -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {F : Point d → Point d} {x : Point d}

def divWithin (F : Point d → Point d) (x : Point d) : ℝ :=
  ∑ i, fderivWithin ℝ (fun y => F y i) (closure D.carrier) x (axis i)

theorem divWithin_smooth (h : ContDiffOn ℝ ∞ F (closure D.carrier)) :
    ContDiffOn ℝ ∞ (D.divWithin F) (closure D.carrier) := by
  apply ContDiffOn.sum
  intro i _
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn h).fderivWithin
    D.uniqueDiffOn_closure (by simp)).clm_apply contDiffOn_const

theorem divWithin_joint {G : ℝ → Point d → Point d}
    (h : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ closure D.carrier)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => D.divWithin (G t)))
      (univ ×ˢ closure D.carrier) := by
  change ContDiffOn ℝ ∞ (fun p : SpaceTime d => ∑ i,
    fderivWithin ℝ (fun y => G p.1 y i) (closure D.carrier) p.2 (axis i)) _
  apply ContDiffOn.sum
  intro i _
  exact (ReturnMotion.spatial_diff_smooth (F := fun t x => G t x i)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn h)).clm_apply contDiffOn_const

theorem divWithin_eq (F : Point d → Point d) (hx : x ∈ D.carrier) :
    D.divWithin F x = ∑ i, fderiv ℝ (fun y => F y i) x (axis i) := by
  simp only [divWithin,fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)]

attribute [local instance] compactCarrier

open scoped Classical in
def divergenceData (F : Point d → Point d) : D.Bulk ℝ :=
  if h : ContinuousOn (D.divWithin F) (closure D.carrier) then
    D.values ⟨_,h.domRestrict⟩
  else 0

theorem divergenceData_ae (h : ContDiffOn ℝ ∞ F (closure D.carrier)) :
    ⇑(D.divergenceData F) =ᵐ[D.bulk] D.divWithin F := by
  rw [divergenceData,dite_eq_left (D.divWithin_smooth h).continuousOn]
  refine (D.values_ae _).trans ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [D.coefficientExt_eq _ hx]
  rfl

theorem divergenceData_zero (h : ContDiffOn ℝ ∞ F (closure D.carrier))
    (hz : ∀ x ∈ D.carrier, ∑ i, fderiv ℝ (fun y => F y i) x (axis i) = 0) :
    D.divergenceData F = 0 := by
  apply Lp.ext
  refine (D.divergenceData_ae h).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 D.bulk).symm)
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact (D.divWithin_eq F hx).trans (hz x hx)

theorem divergenceData_mass [NeZero d] (h : ContDiffOn ℝ ∞ F (closure D.carrier))
    (hz : EqOn F 0 (frontier D.carrier)) : D.scalarMass (D.divergenceData F) = 0 := by
  have hm : ∀ᵐ x ∂D.bulk, x ∈ closure D.carrier :=
    (ae_restrict_mem D.isOpen.measurableSet).mono fun _ hx => subset_closure hx
  have hc (i : Fin d) : ContDiffOn ℝ ∞ (fun y => F y i) (closure D.carrier) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn h
  have hi (i : Fin d) : Integrable
      (fun x => fderivWithin ℝ (fun y => F y i) (closure D.carrier) x (axis i)) D.bulk :=
    integrable_on_support D.compact_closure hm
      (((hc i).fderivWithin D.uniqueDiffOn_closure (m := ∞) (by simp)).continuousOn.clm_apply
        continuousOn_const)
  rw [scalarMass_eq,integral_congr_ae (D.divergenceData_ae h)]
  unfold divWithin
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  apply (mul_eq_zero.mp (show (Area.surfaceScale d : ℝ) *
    (∫ x, fderivWithin ℝ (fun y => F y i) (closure D.carrier) x (axis i) ∂D.bulk) = 0 from
      ?_)).resolve_left (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')
  rw [← Gauss.direction_closure D (hc i) (axis i)]
  apply integral_eq_zero_of_ae
  filter_upwards [D.ae_boundary] with x hx
  simp [hz hx]

end NavierStokes.Domain
