module

public import NavierStokes.Stokes.TransportOrbit

/-! # Differentiate the weak load without differentiating the body force -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.Motion

variable {d : ℕ} {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (M : D.Motion P) {f : D.Velocity} {g : Fin d → Point d → ℝ}
  (hg : ∀ i, ContDiff ℝ ∞ (g i)) (he : ∀ i, ⇑(D.componentBulk i f) =ᵐ[D.bulk] g i)

def diffColumnLoad (v : P) (i : Fin d) : D.Velocity →L[ℝ] (D.StokesX →L[ℝ] ℝ) :=
  -((innerSL ℝ).bilinearComp (D.componentBulk i)
    (M.along v ∘L D.componentH1L i ∘L D.stokesVelocity))

def diffLoad (v : P) : D.Velocity →L[ℝ] (D.StokesX →L[ℝ] ℝ) :=
  ∑ i, M.diffColumnLoad v i

variable [NeZero d]

include he in
theorem diffColumnLoad_eq (i : Fin d) (v : P) :
    fderiv ℝ (fun p => D.columnLoad i (M.density (hg i) p)) 0 v = M.diffColumnLoad v i f := by
  have h := (D.columnLoad i).hasFDerivAt.comp 0
    ((M.density_smooth (hg i)).differentiable (by simp) 0).hasFDerivAt
  rw [show (fun p => D.columnLoad i (M.density (hg i) p)) =
    D.columnLoad i ∘ M.density (hg i) from rfl,h.fderiv,ContinuousLinearMap.comp_apply]
  apply ContinuousLinearMap.ext
  intro Z
  rw [D.columnLoad_apply,M.density_parts (hg i) (he i)]
  rfl

include he in
theorem diffLoad_eq (v : P) :
    fderiv ℝ (M.smoothLoad hg) 0 v = M.diffLoad v f := by
  unfold smoothLoad diffLoad
  rw [fderiv_fun_sum (A := fun i p => D.columnLoad i (M.density (hg i) p)) (fun i _ =>
    ((D.columnLoad i).contDiff.comp (M.density_smooth (hg i))).differentiable (by simp) 0),
    sum_apply,sum_apply]
  exact Finset.sum_congr rfl fun i _ => M.diffColumnLoad_eq hg he i v

set_option synthInstance.maxHeartbeats 85000 in
def diffSolve (v : P) : D.Velocity →L[ℝ] D.StokesX :=
  D.saddleSolve ∘L (M.diffLoad v - fderiv ℝ M.saddleForm 0 v ∘L D.stokesSolve)

omit [NeZero d] in
private theorem derivative_solution {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : P → X →L[ℝ] Y}
    {w : P → X} {B : P → Y} (ha : DifferentiableAt ℝ A 0)
    (hw : DifferentiableAt ℝ w 0) (he : (fun p => A p (w p)) =ᶠ[𝓝 0] B) (v : P)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : G) (R : Y →L[ℝ] X)
    (S : G →L[ℝ] X) (L : G →L[ℝ] Y) (hr : ∀ x, R (A 0 x) = x)
    (hs : w 0 = S F) (hl : fderiv ℝ B 0 v = L F) :
    fderiv ℝ w 0 v = (R ∘L (L - fderiv ℝ A 0 v ∘L S)) F := by
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply ha hw] at h
  have h' : A 0 (fderiv ℝ w 0 v) = fderiv ℝ B 0 v - fderiv ℝ A 0 v (w 0) :=
    eq_sub_iff_add_eq.mpr (DFunLike.congr_fun h v)
  rw [hs,hl] at h'
  exact (hr _).symm.trans (congrArg R h')

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 850000 in
include hg he in
theorem diffSolve_eq {w : P → D.StokesX} (hw : DifferentiableAt ℝ w 0)
    (ht : M.PairTransport (D.stokesSolve f) w) (v : P) :
    fderiv ℝ w 0 v = M.diffSolve v f := by
  have he' : (fun p => M.saddleForm p (w p)) =ᶠ[𝓝 0] M.smoothLoad hg := by
    filter_upwards [ht,M.eventually_chain] with p hp hi
    obtain ⟨A,ha,hj,hp'⟩ := hp
    rw [hp',M.smooth_solution_pull hg he ha hj hi]
  exact derivative_solution (X := D.StokesX) (Y := D.StokesX →L[ℝ] ℝ)
    (A := M.saddleForm) (B := M.smoothLoad hg) (w := w) (M.saddleForm_smooth.differentiableAt (by simp)) hw he' v
    f D.saddleSolve D.stokesSolve (M.diffLoad v) (fun x => by rw [M.saddleForm_zero,D.solve_saddle])
    ht.zero (M.diffLoad_eq hg he v)

end NavierStokes.Domain.Motion
