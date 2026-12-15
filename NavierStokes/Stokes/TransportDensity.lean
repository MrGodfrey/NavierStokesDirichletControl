module

public import NavierStokes.Stokes.TransportOrbit

/-! # Determination by smooth vector loads -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology Distributions

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def axisField (i : Fin d) : D.Bulk ℝ →L[ℝ] D.Velocity :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)).compLpL 2 D.bulk

theorem axisField_sum (u : D.Velocity) :
    u = ∑ i : Fin d, D.axisField i (D.componentBulk i u) := by
  let g : D.Derivs ℝ := WithLp.toLp 2 fun i => D.componentBulk i u
  have he : u = D.vectorize g := D.velocity_ext fun i => (D.component_vectorize g i).symm
  calc
    u = D.vectorize g := he
    _ = _ := by rw [vectorize,sum_apply]; rfl

theorem axisField_smooth (i : Fin d) (φ : 𝓓(D.region, ℝ)) (j : Fin d) :
    ⇑(D.componentBulk j (D.axisField i (D.testScalar φ))) =ᵐ[D.bulk]
      fun x => φ x * axis i j := by
  refine (D.componentBulk_ae j _).trans ?_
  have he : ⇑(D.axisField i (D.testScalar φ)) =ᵐ[D.bulk] fun x => D.testScalar φ x • axis i :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)).coeFn_compLp _
  filter_upwards [he,D.testScalar_ae φ] with x hx hy
  rw [hx,hy]
  rfl

theorem smooth_velocity_ext {F G : StrongDual ℝ D.Velocity}
    (h : ∀ (f : D.Velocity) (g : Fin d → Point d → ℝ),
      (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, ⇑(D.componentBulk i f) =ᵐ[D.bulk] g i) → F f = G f) :
    F = G := by
  have he (i : Fin d) : F ∘L D.axisField i = G ∘L D.axisField i := by
    apply D.scalarFunctional_ext
    intro φ
    exact h _ (fun j x => φ x * axis i j) (fun _ => φ.contDiff.mul contDiff_const)
      (D.axisField_smooth i φ)
  apply ContinuousLinearMap.ext
  intro u
  rw [D.axisField_sum u,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (he i) _

theorem smooth_l2_ext {F G : D.Velocity →L[ℝ] D.Bulk ℝ}
    (h : ∀ (f : D.Velocity) (g : Fin d → Point d → ℝ),
      (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, ⇑(D.componentBulk i f) =ᵐ[D.bulk] g i) → F f = G f) :
    F = G := by
  apply ContinuousLinearMap.ext
  intro u
  apply D.scalarTest_ext
  intro φ
  rw [real_inner_comm,real_inner_comm (D.testScalar φ) _]
  let l : StrongDual ℝ (D.Bulk ℝ) := innerSL ℝ (D.testScalar φ)
  have he : l ∘L F = l ∘L G := D.smooth_velocity_ext fun f g hg hf =>
    congrArg l (h f g hg hf)
  exact DFunLike.congr_fun he u

end NavierStokes.Domain
