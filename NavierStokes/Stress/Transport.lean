module

public import NavierStokes.Stress.ClosedGauss

/-! # Integrating transport by a solenoidal field up to the wall -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

/-- No tangency is assumed because the harmonic correction at the next order
has nonzero normal trace. -/
structure SmoothSolenoidal (A : Point d → Point d) : Prop where
  smooth : ContDiffOn ℝ ∞ A (closure D.carrier)
  div : ∀ x ∈ D.carrier, ∑ i, fderiv ℝ (fun y => A y i) x (axis i) = 0

variable {D} {A : Point d → Point d} {f : Point d → ℝ}

theorem IsPotential.solenoidal {Q : Set (Point d)} (h : D.IsPotential Q A) :
    D.SmoothSolenoidal A := ⟨h.smooth,h.div⟩

theorem closure_diff_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Point d → E} (hg : ContDiffOn ℝ ∞ g (closure D.carrier))
    {x : Point d} (hx : x ∈ D.carrier) : DifferentiableAt ℝ g x :=
  (hg.contDiffAt (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)).differentiableAt
    (by simp)

theorem bulk_deriv_int (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (hA : ContinuousOn A (closure D.carrier)) :
    Integrable (fun x => fderiv ℝ f x (A x)) D.bulk := by
  have hm := ae_restrict_mem (μ := volume) D.isOpen.measurableSet
  refine (integrable_on_support D.compact_closure
    (μ := D.bulk) (hm.mono fun _ hx => subset_closure hx)
    ((hf.fderivWithin D.uniqueDiffOn_closure (m := ∞) (by simp)).continuousOn.clm_apply hA)).congr ?_
  filter_upwards [hm] with x hx
  rw [fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)]

variable [NeZero d]

theorem wall_transport_int (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (hA : ContinuousOn A (closure D.carrier)) :
    Integrable (fun x => f x * ⟪D.normal x,A x⟫) D.surface :=
  integrable_on_support D.compact_boundary D.ae_boundary
    ((hf.continuousOn.mono frontier_subset_closure).mul
      (D.normal_continuousOn.inner (𝕜 := ℝ) (hA.mono frontier_subset_closure)))

theorem SmoothSolenoidal.transport (h : D.SmoothSolenoidal A)
    (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) :
    (∫ x, f x * ⟪D.normal x,A x⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ∫ x, fderiv ℝ f x (A x) ∂D.bulk := by
  have hc (i : Fin d) : ContDiffOn ℝ ∞ (fun x => A x i) (closure D.carrier) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn h.smooth
  let g := fun (i : Fin d) (x : Point d) => f x * A x i
  have hg (i) : ContDiffOn ℝ ∞ (g i) (closure D.carrier) := hf.mul (hc i)
  have hi (i) := wall_transport_int (hg i) (continuousOn_const (c := axis i))
  have hj (i) := bulk_deriv_int (hg i) (continuousOn_const (c := axis i))
  calc
    _ = ∫ x, ∑ i, g i x * ⟪D.normal x,axis i⟫ ∂D.surface := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change f x * ⟪D.normal x,A x⟫ = _
      conv_lhs => rw [← sum_axis (A x),inner_sum]
      simp only [g,real_inner_smul_right,Finset.mul_sum,mul_assoc]
    _ = ∑ i, ∫ x, g i x * ⟪D.normal x,axis i⟫ ∂D.surface :=
      integral_finsetSum _ (fun i _ => hi i)
    _ = ∑ i, (Area.surfaceScale d : ℝ) * ∫ x, fderiv ℝ (g i) x (axis i) ∂D.bulk := by
      refine Finset.sum_congr rfl fun i _ => (Gauss.direction_closure D (hg i) (axis i)).trans ?_
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      rw [fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)]
    _ = _ := by
      rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hj i)]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      simp only [g,fun i => fderiv_fun_mul (closure_diff_at hf hx) (closure_diff_at (hc i) hx),
        add_apply,smul_apply,smul_eq_mul,
        Finset.sum_add_distrib,← Finset.mul_sum,h.div x hx,mul_zero,zero_add]
      conv_rhs => rw [← sum_axis (A x),map_sum]
      simp only [map_smul,smul_eq_mul]

end NavierStokes.Domain
