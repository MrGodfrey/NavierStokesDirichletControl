module

public import NavierStokes.Stokes.TransportPull

/-! # Smooth families of Stokes forms in transported coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.Motion

set_option synthInstance.maxHeartbeats 85000

variable {d : ℕ} {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (M : D.Motion P)

scoped instance pairGroup (D : Domain d) : NormedAddCommGroup D.StokesX := inferInstance
scoped instance pairSpace (D : Domain d) : NormedSpace ℝ D.StokesX := inferInstance
scoped instance pairDualGroup (D : Domain d) : NormedAddCommGroup (D.StokesX →L[ℝ] ℝ) := inferInstance
scoped instance pairDualSpace (D : Domain d) : NormedSpace ℝ (D.StokesX →L[ℝ] ℝ) := inferInstance

def column (i : Fin d) (p : P) : D.StokesX →L[ℝ] D.Derivs ℝ :=
  M.gradient p ∘L D.componentH1L i ∘L D.stokesVelocity

def velocityForm (i : Fin d) (p : P) : D.StokesX →L[ℝ] (D.StokesX →L[ℝ] ℝ) :=
  (innerSL ℝ).bilinearComp (D.diagonal (M.weight p) ∘L M.column i p) (M.column i p)

def divForm (p : P) : D.StokesX →L[ℝ] D.Bulk ℝ :=
  ∑ i, D.projD i ∘L M.column i p

def massForm (p : P) : D.StokesX →L[ℝ] ℝ :=
  D.scalarMass ∘L M.weight p ∘L D.stokesPressure

def crossPQ (p : P) : D.StokesX →L[ℝ] (D.StokesX →L[ℝ] ℝ) :=
  (innerSL ℝ).bilinearComp (M.weight p ∘L D.stokesPressure) (M.divForm p)
def crossQP (p : P) : D.StokesX →L[ℝ] (D.StokesX →L[ℝ] ℝ) :=
  (innerSL ℝ).bilinearComp (M.weight p ∘L M.divForm p) D.stokesPressure
def pressureMass (p : P) : D.StokesX →L[ℝ] (D.StokesX →L[ℝ] ℝ) :=
  (innerSL ℝ).bilinearComp (M.massForm p) (M.massForm p)

def saddleForm (p : P) : D.StokesX →L[ℝ] (D.StokesX →L[ℝ] ℝ) :=
  (∑ i, M.velocityForm i p) -
    M.crossPQ p + M.crossQP p + M.pressureMass p

theorem column_smooth (i : Fin d) : ContDiffAt ℝ ∞ (M.column i) 0 :=
  M.gradient_smooth.clm_comp contDiffAt_const

theorem velocityForm_smooth (i : Fin d) : ContDiffAt ℝ ∞ (M.velocityForm i) 0 :=
  smooth_bilinearComp (innerSL ℝ)
    ((D.diagonal_smooth.comp M.smooth_weight).contDiffAt.clm_comp (M.column_smooth i))
    (M.column_smooth i)

theorem divForm_smooth : ContDiffAt ℝ ∞ M.divForm 0 := by
  unfold divForm
  exact ContDiffAt.sum fun i _ => contDiffAt_const.clm_comp (M.column_smooth i)

theorem massForm_smooth : ContDiffAt ℝ ∞ M.massForm 0 :=
  contDiffAt_const.clm_comp (M.smooth_weight.contDiffAt.clm_comp contDiffAt_const)

theorem crossPQ_smooth : ContDiffAt ℝ ∞ M.crossPQ 0 :=
  smooth_bilinearComp (innerSL ℝ)
    (M.smooth_weight.contDiffAt.clm_comp contDiffAt_const) M.divForm_smooth

theorem crossQP_smooth : ContDiffAt ℝ ∞ M.crossQP 0 :=
  smooth_bilinearComp (innerSL ℝ)
    (M.smooth_weight.contDiffAt.clm_comp M.divForm_smooth) contDiffAt_const

theorem pressureMass_smooth : ContDiffAt ℝ ∞ M.pressureMass 0 :=
  smooth_bilinearComp (innerSL ℝ) M.massForm_smooth M.massForm_smooth

theorem saddleForm_smooth : ContDiffAt ℝ ∞ M.saddleForm 0 := by
  have h : ContDiffAt ℝ ∞ (fun p => ∑ i, M.velocityForm i p) 0 :=
    ContDiffAt.sum fun i _ => M.velocityForm_smooth i
  exact ((h.sub M.crossPQ_smooth).add M.crossQP_smooth).add M.pressureMass_smooth

theorem velocityForm_apply (i : Fin d) (p : P) (U Z : D.StokesX) :
    M.velocityForm i p U Z =
      ⟪D.diagonal (M.weight p) (M.column i p U),M.column i p Z⟫ := rfl

theorem divForm_apply (p : P) (U : D.StokesX) :
    M.divForm p U = ∑ i, M.column i p U i := by
  rw [divForm,sum_apply]
  rfl

theorem saddleForm_apply (p : P) (U Z : D.StokesX) :
    M.saddleForm p U Z =
      (∑ i, M.velocityForm i p U Z) - ⟪M.weight p U.2,M.divForm p Z⟫ +
      ⟪M.weight p (M.divForm p U),Z.2⟫ + M.massForm p U * M.massForm p Z := by
  rw [← Real.inner_apply]
  simp only [saddleForm,add_apply,sub_apply,sum_apply]
  rfl

end NavierStokes.Domain.Motion
