module

public import NavierStokes.Stokes.TransportDensity
public import NavierStokes.Stokes.TransportDerivative

/-! # Extension of the first material derivatives to arbitrary L² loads -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology Distributions

namespace NavierStokes.Domain.Motion

variable {d : ℕ} [NeZero d] {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (M : D.Motion P) {f : D.Velocity} {g : Fin d → Point d → ℝ}
  (hg : ∀ i, ContDiff ℝ ∞ (g i)) (he : ∀ i, ⇑(D.componentBulk i f) =ᵐ[D.bulk] g i)

include hg he in
theorem diffSolve_velocity_smooth (v : P) (i : Fin d) :
    (D.componentH1 i (M.diffSolve v f).1).val.fst =
      M.along v (D.componentH1 i (D.stokesSolve f).1) := by
  obtain ⟨w,hw,ht⟩ := M.smooth_pair hg he
  let L := D.scalarEmbed ∘L D.componentH1L i ∘L D.stokesVelocity
  have hd := hw.differentiableAt (by simp)
  have hl := L.hasFDerivAt.comp 0 hd.hasFDerivAt
  have hx := M.pull_deriv (w := L ∘ w) (u := D.componentH1 i (D.stokesSolve f).1)
    (ht.velocity i) hl.differentiableAt v
  rw [hl.fderiv,ContinuousLinearMap.comp_apply,M.diffSolve_eq hg he hd ht v] at hx
  exact hx

include hg he in
theorem diffSolve_pressure_smooth (v : P) (φ : 𝓓(D.region, ℝ)) :
    ⟪fderiv ℝ (M.density φ.contDiff) 0 v,(D.stokesSolve f).2⟫ =
      -⟪D.testScalar φ,(M.diffSolve v f).2⟫ := by
  obtain ⟨w,hw,ht⟩ := M.smooth_pair hg he
  have hd := hw.differentiableAt (by simp)
  have hl := D.stokesPressure.hasFDerivAt.comp 0 hd.hasFDerivAt
  have hx := M.density_deriv φ.contDiff (D.testScalar_ae φ)
    (w := D.stokesPressure ∘ w) (u := (D.stokesSolve f).2) ht.pressure hl.differentiableAt v
  rw [hl.fderiv,ContinuousLinearMap.comp_apply,M.diffSolve_eq hg he hd ht v] at hx
  exact hx

theorem diffSolve_velocity (v : P) (f : D.Velocity) (i : Fin d) :
    (D.componentH1 i (M.diffSolve v f).1).val.fst =
      M.along v (D.componentH1 i (D.stokesSolve f).1) := by
  let L := D.componentH1L i ∘L D.stokesVelocity
  have h : D.scalarEmbed ∘L L ∘L M.diffSolve v = M.along v ∘L L ∘L D.stokesSolve :=
    D.smooth_l2_ext fun _ _ hs ha => M.diffSolve_velocity_smooth hs ha v i
  exact DFunLike.congr_fun h f

theorem diffSolve_pressure (v : P) (f : D.Velocity) (φ : 𝓓(D.region, ℝ)) :
    ⟪fderiv ℝ (M.density φ.contDiff) 0 v,(D.stokesSolve f).2⟫ =
      -⟪D.testScalar φ,(M.diffSolve v f).2⟫ := by
  let L : StrongDual ℝ (D.Bulk ℝ) := innerSL ℝ (fderiv ℝ (M.density φ.contDiff) 0 v)
  let R : StrongDual ℝ (D.Bulk ℝ) := -(innerSL ℝ (D.testScalar φ))
  have h : L ∘L D.stokesPressure ∘L D.stokesSolve = R ∘L D.stokesPressure ∘L M.diffSolve v :=
    D.smooth_velocity_ext fun _ _ hs ha => M.diffSolve_pressure_smooth hs ha v φ
  exact DFunLike.congr_fun h f

end NavierStokes.Domain.Motion
