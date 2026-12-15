module

public import NavierStokes.Layers.CollarSolenoidal
public import NavierStokes.Spaces.AreaFlux

/-! # The zero-flux compatibility condition for the harmonic correction -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

theorem Piola.div_coords {u : Point d → Point d} {x : Point d} (hu : DifferentiableAt ℝ u x) :
    Piola.div u x = ∑ i, fderiv ℝ (fun z => u z i) x (axis i) := by
  rw [Piola.div,Piola.tr_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : HasFDerivAt (fun z => u z i) (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fderiv ℝ u x) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt
  rw [h.fderiv]
  rfl

variable [NeZero d]

theorem Piola.gauss (D : Domain d) {u : Point d → Point d} (hu : ContDiff ℝ ∞ u) :
    (∫ x, ⟪D.normal x,u x⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ∫ x, Piola.div u x ∂D.bulk := by
  have hi (i : Fin d) : ContDiff ℝ ∞ (fun x => u x i) := contDiff_euclidean.mp hu i
  have hw (i) : Integrable (fun x => u x i * ⟪D.normal x,axis i⟫) D.surface :=
    (Gauss.normal_weight D (hi i) i).integrable (by norm_num)
  have hb (i) : Integrable (fun x => fderiv ℝ (fun y => u y i) x (axis i)) D.bulk :=
    (D.continuous_mem_bulk (((hi i).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := axis i)))).integrable (by norm_num)
  have he (x : Point d) : ⟪D.normal x,u x⟫ = ∑ i, u x i * ⟪D.normal x,axis i⟫ := by
    conv_lhs => rw [← sum_axis (u x),inner_sum]
    simp only [real_inner_smul_right]
  simp_rw [he,Piola.div_coords (hu.differentiable (by simp) _)]
  rw [integral_finsetSum _ (fun i _ => hw i),integral_finsetSum _ (fun i _ => hb i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Gauss.integral_direction D (hi i) (axis i)

theorem TailProfile.integral_Q_zero (P : D.TailProfile) :
    (∫ y, P.Q 0 y ∂D.surface) = 0 := by
  obtain ⟨T⟩ := D.tubeWidth_exists
  have he : (fun x => ⟪D.normal x,T.solenoidal P 1 x⟫) =ᵐ[D.surface]
      fun x => -P.Q 0 x := by
    filter_upwards [D.ae_boundary] with x hx
    have hh := T.solenoidal_normal P 1 hx
    rwa [T.inward_wall hx,inner_neg_left,one_mul,neg_eq_iff_eq_neg] at hh
  have hd : (∫ x, Piola.div (T.solenoidal P 1) x ∂D.bulk) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact T.solenoidal_div P one_pos hx
  have h := Piola.gauss D (T.solenoidal_smooth P one_pos)
  rwa [integral_congr_ae he,integral_neg,hd,mul_zero,neg_eq_zero] at h

end NavierStokes.Domain
