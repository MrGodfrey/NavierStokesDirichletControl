module

public import NavierStokes.Stokes.TransportIdentity

/-! # Smooth body loads and the Stokes solution in moving coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def columnLoad (i : Fin d) : D.Bulk ℝ →L[ℝ] (D.StokesX →L[ℝ] ℝ) :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ (D.Bulk ℝ))
    (D.scalarEmbed ∘L D.componentH1L i ∘L D.stokesVelocity)

theorem columnLoad_apply (i : Fin d) (f : D.Bulk ℝ) (Z : D.StokesX) :
    D.columnLoad i f Z = ⟪f,(D.componentH1 i Z.1).val.fst⟫ := rfl

namespace Motion

variable {D} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (M : D.Motion P)
  {f : D.Velocity} {g : Fin d → Point d → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
  (he : ∀ i, ⇑(D.componentBulk i f) =ᵐ[D.bulk] g i)

def smoothLoad (p : P) : D.StokesX →L[ℝ] ℝ :=
  ∑ i, D.columnLoad i (M.density (hg i) p)

theorem smoothLoad_smooth : ContDiff ℝ ∞ (M.smoothLoad hg) :=
  ContDiff.sum (f := fun i p => D.columnLoad i (M.density (hg i) p))
    fun i _ => (D.columnLoad i).contDiff.comp (M.density_smooth (hg i))

include he in
theorem density_pull (i : Fin d) {p : P} {A : D.Reparam} (ha : A.f = M.phi p) :
    M.density (hg i) p = M.weight p (A.pull (D.componentBulk i f)) := by
  unfold density
  apply congrArg (M.weight p)
  apply Lp.ext
  refine (D.family_ae _ _).trans (EventuallyEq.trans ?_
    ((A.pull_ae _).trans (A.quasi.ae_eq_comp (he i))).symm)
  rw [ha]
  exact EventuallyEq.rfl

variable [NeZero d]

include he in
theorem smoothLoad_pull {p : P} {A : D.Reparam} (ha : A.f = M.phi p)
    (hj : ∀ x, 0 < M.J p x) (Z : D.StokesX) :
    M.smoothLoad hg p (pullPair ha Z) = D.stokesLoad f Z := by
  rw [D.stokesLoad_apply,D.velocity_inner_components,smoothLoad,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.columnLoad_apply,M.density_pull hg he i ha]
  change ⟪_,(D.componentH1 i (pullDirichlet ha Z.1)).val.fst⟫ = _
  rw [pullDirichlet_component,pullH1_fst,D.componentH1_fst]
  exact (inner_change A ha hj _ _).symm

include he in
theorem smooth_solution_pull {p : P} {A : D.Reparam} (ha : A.f = M.phi p)
    (hj : ∀ x, 0 < M.J p x) (hi : (M.chain p).IsInvertible) :
    M.saddleForm p (pullPair ha (D.stokesSolve f)) = M.smoothLoad hg p := by
  apply pullPair_ext ha
  intro Z
  rw [M.saddleForm_pull ha hj hi,D.saddle_stokesSolve,M.smoothLoad_pull hg he ha hj]

end Motion
end NavierStokes.Domain
