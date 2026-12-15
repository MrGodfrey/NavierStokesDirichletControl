module

public import NavierStokes.Stokes.FiniteRegularity
public import NavierStokes.Stokes.NormalEstimate

/-! # Continuous velocity and pressure solution maps in the finite Sobolev scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

open High

variable {d : ℕ} [NeZero d] (D : Domain d) (k : ℕ)

theorem exists_stokesVelocityLift :
    ∃ A : D.vectorSobolev k →L[ℝ] D.vectorSobolev (k+2), ∀ z,
      D.vectorSobolevEmbed (k+2) (A z) = (D.stokesSolve (D.vectorSobolevEmbed k z)).1.val.fst :=
  D.vectorSobolev_lift (k+2)
    (D.H10Embed ∘L D.stokesVelocity ∘L D.stokesSolve ∘L D.vectorSobolevEmbed k)
    fun z => (D.vectorSobolev_range (k+2) _).mpr
      (D.stokesSolve_reg k _ (D.vectorSobolev_reg k z)).1

theorem exists_stokesPressureLift :
    ∃ A : D.vectorSobolev k →L[ℝ] D.sobolev (k+1), ∀ z,
      D.sobolevEmbed (k+1) (A z) = (D.stokesSolve (D.vectorSobolevEmbed k z)).2 :=
  closed_lift _ (D.sobolevEmbed_injective (k+1))
    (D.stokesPressure ∘L D.stokesSolve ∘L D.vectorSobolevEmbed k)
    fun z => (D.sobolev_range (k+1) _).mpr
      (D.stokesSolve_reg k _ (D.vectorSobolev_reg k z)).2

def stokesVelocityLift : D.vectorSobolev k →L[ℝ] D.vectorSobolev (k+2) :=
  (D.exists_stokesVelocityLift k).choose

def stokesPressureLift : D.vectorSobolev k →L[ℝ] D.sobolev (k+1) :=
  (D.exists_stokesPressureLift k).choose

theorem stokesVelocityLift_apply (z : D.vectorSobolev k) :
    D.vectorSobolevEmbed (k+2) (D.stokesVelocityLift k z) =
      (D.stokesSolve (D.vectorSobolevEmbed k z)).1.val.fst :=
  (D.exists_stokesVelocityLift k).choose_spec z

theorem stokesPressureLift_apply (z : D.vectorSobolev k) :
    D.sobolevEmbed (k+1) (D.stokesPressureLift k z) =
      (D.stokesSolve (D.vectorSobolevEmbed k z)).2 :=
  (D.exists_stokesPressureLift k).choose_spec z

theorem stokes_sobolev_estimate (z : D.vectorSobolev k) :
    ‖D.stokesVelocityLift k z‖ + ‖D.stokesPressureLift k z‖ ≤
      (‖D.stokesVelocityLift k‖ + ‖D.stokesPressureLift k‖) * ‖z‖ := by
  rw [add_mul]
  exact add_le_add ((D.stokesVelocityLift k).le_opNorm z) ((D.stokesPressureLift k).le_opNorm z)

theorem stokesVelocityLift_of_test (z : D.vectorSobolev k) (v : D.VGraph)
    (hv : ∀ w : D.VGraph, ⟪v.val.snd,w.val.snd⟫ = ⟪D.vectorSobolevEmbed k z,w.val.fst⟫) :
    D.vectorSobolevEmbed (k+2) (D.stokesVelocityLift k z) = v.val.fst := by
  rw [D.stokesVelocityLift_apply,D.stokesSolve_of_test _ v hv]
  rfl

end NavierStokes.Domain
