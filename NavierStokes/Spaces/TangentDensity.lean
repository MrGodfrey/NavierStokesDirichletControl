module

public import NavierStokes.Spaces.TangentKernel
public import NavierStokes.Spaces.TangentialTrace

/-!
# Density of velocity fields with normal-only boundary values

The lifting uses a compactly supported variable-radius smoothing, with
the same H¹ bound for every coordinate derivative. Subtracting its
antisymmetric pairs removes the tangential component of a given trace.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Domain

noncomputable section

variable {d : ℕ} (D : Domain d) [NeZero d]

theorem tangentOperator_exists : Nonempty D.TangentOperator := by
  obtain ⟨R⟩ := D.tangentRadius_exists
  let k := (standardKernel d one_pos).weight
  have hk : ContDiff ℝ ∞ k := (standardKernel d one_pos).smooth
  have hc : tsupport k ⊆ TangentRadius.ballSet d := (standardKernel_support one_pos).subset
  have hm : (∫ y in TangentRadius.ballSet d, k y) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact (standardKernel d one_pos).mass
    · exact fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hc h))
  obtain ⟨T,hT,h0,he⟩ := R.linear_lift hk
  refine ⟨⟨T,fun {f} hf => ?_,hT,h0,fun {f} hf => ?_,?_⟩⟩
  · rw [he hf]
    exact R.lift_smooth hk hf
  · rw [he hf]
    exact R.lift_boundary hk hm hf
  choose C hC using fun i : Fin d => R.average_bound (R.amplitude_smooth hk (axis i))
  obtain ⟨M,hM⟩ := (finite_range C).bddAbove
  refine ⟨M,fun i {f z z'} hf hz => ?_⟩
  rw [he hf.1,R.lift_average hk hc hf.1] at hz
  exact (hC i hf hz).trans (mul_le_mul_of_nonneg_right (hM (mem_range_self i)) (norm_nonneg _))

def tangentOperator : D.TangentOperator := D.tangentOperator_exists.some

theorem lift_tangent {u : D.Velocity} {a : D.Wall (Point d)} (ha : D.HasTrace u a) :
    ∃ v ∈ D.H, D.HasTrace v (a - D.normalWall (D.componentWall a)) :=
  D.tangentOperator.lift_tangent ha

theorem subtract_tangent {Γ : Set (Point d)} {u : D.Velocity} (hu : u ∈ D.VGamma Γ) :
    ∃ v ∈ D.H, u - v ∈ D.VNormal Γ :=
  D.tangentOperator.subtract_tangent hu

theorem closure_VNormal_eq_L2Gamma (Γ : Set (Point d)) :
    closure (D.VNormal Γ) = D.L2Gamma Γ :=
  D.tangentOperator.closure_VNormal_eq_L2Gamma Γ

end
end NavierStokes.Domain
