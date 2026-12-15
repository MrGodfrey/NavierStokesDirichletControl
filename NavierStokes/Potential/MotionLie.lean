module

public import NavierStokes.Potential.MotionDerivative
public import NavierStokes.Potential.MotionPullback

/-! # Lie transport of the Eulerian one-form -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain.ReturnMotion.Material

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)}
  {M : D.ReturnMotion B C K} {w₀ w : Point d → Point d}
  (P : M.Material w₀ w) {x : Point d}

theorem moving (t : ℝ) (hx : x ∈ D.carrier) :
    HasDerivAt (fun s => P.field s (M.X s x))
      (deriv (fun s => P.field s (M.X t x)) t +
        fderiv ℝ (P.field t) (M.X t x) (M.U t (M.X t x))) t :=
  moving_partial (γ := fun s => M.X s x)
    ((smooth_at P.field_smooth t (M.flow.interior M.generated.wall t hx)).differentiableAt
      (by simp)) (M.flow.deriv x (subset_closure hx) t)

theorem moving_pair (t : ℝ) (hx : x ∈ D.carrier) (v : Point d) :
    ⟪M.DX t x v,deriv (fun s => P.field s (M.X t x)) t +
      fderiv ℝ (P.field t) (M.X t x) (M.U t (M.X t x))⟫ +
      ⟪fderiv ℝ (M.U t) (M.X t x) (M.DX t x v),P.field t (M.X t x)⟫ =
      ⟪M.DX t x v,P.source t (M.X t x)⟫ := by
  have he : (fun s => ⟪M.DX s x v,P.field s (M.X s x)⟫) = fun s => ⟪v,P.F s x⟫ := by
    funext s
    rw [← ContinuousLinearMap.adjoint_inner_right,P.field_pullback s (subset_closure hx)]
  have h₁ := (M.linearized t hx v).inner ℝ (P.moving t hx)
  have h₂ := (hasDerivAt_const t v).inner ℝ (P.derivative t x)
  rw [he] at h₁
  rw [inner_zero_left,add_zero,← P.source_pullback t hx,
    ContinuousLinearMap.adjoint_inner_right] at h₂
  exact h₁.unique h₂

/-- Equation (lie), with the control extended by zero to all of space-time. -/
theorem lie (t : ℝ) (hx : x ∈ D.carrier) :
    deriv (fun s => P.field s x) t + fderiv ℝ (P.field t) x (M.U t x) +
      ContinuousLinearMap.adjoint (fderiv ℝ (M.U t) x) (P.field t x) = P.source t x := by
  apply ext_inner_left ℝ
  intro v
  have he := P.moving_pair t (M.back_inside t hx) (M.DB t x v)
  have hi : M.DX t (M.back t x) (M.DB t x v) = v :=
    DFunLike.congr_fun (M.DX_DB t (subset_closure hx)) v
  rw [hi,M.forward_back t (subset_closure hx)] at he
  rw [inner_add_right,ContinuousLinearMap.adjoint_inner_right]
  exact he

end NavierStokes.Domain.ReturnMotion.Material
