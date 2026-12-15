module

public import NavierStokes.Observability.AdjointSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A single uniform estimate for all admissible adjoint slices

Only coefficients, spatial jets and the physical equation are inputs.
The same constants apply to every time, subinterval and solution having
the prescribed upper bound on the background coefficients.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {O : Domain d} {M : ℝ} {W : Set (Point d)} {χ η : Point d → ℝ}

/-- Classical data on one time slice, with K a common majorant of the
four squared Sobolev norms. V and P are the time derivatives of the
background and pressure. -/
structure Slice (D : Domain d) (M : ℝ) where
  B : Components d
  V : Components d
  u : Components d
  T : Components d
  p : Point d → ℝ
  P : Point d → ℝ
  K : ℝ
  coeff : ∀ i, CoeffJet D 3 M (B i)
  coeffTime : ∀ i, CoeffJet D 1 M (V i)
  uJet : ∀ i, L2Jet D 3 K (u i)
  TJet : ∀ i, L2Jet D 2 K (T i)
  pJet : L2Jet D 3 K p
  PJet : L2Jet D 1 K P
  physical : PhysicalMomentum D B u T p
  div : SolenoidalOn D u
  divTime : SolenoidalOn D T

namespace Slice

variable (S : Slice D M)

/-- Pressure with B·u subtracted. -/
def shifted := shiftPressure S.B S.u S.p

/-- Time derivative of the shifted pressure. -/
def shiftedTime := shiftJet S.B S.V S.u S.T S.P

theorem smooth (i : Fin d) : ContDiff ℝ ∞ (S.u i) := (S.uJet i).smooth

theorem shifted_smooth : ContDiff ℝ ∞ S.shifted :=
  shift_smooth (fun i => (S.coeff i).smooth) S.smooth S.pJet.smooth

theorem balance : PressureBalance D S.B S.u S.T S.shifted :=
  shifted_balance (fun i => (S.coeff i).smooth) S.smooth S.pJet.smooth S.physical

theorem heat_bound {x : Point d} (hx : x ∈ D.carrier) :
    (∑ i, (S.T i x - lap (S.u i) x)^2) ≤ 8 * (d:ℝ)^3 * M^2 * velocityJet S.u x +
      2 * ‖gradient S.shifted x‖^2 :=
  heat_source_sq S.coeff S.smooth S.pJet.smooth S.physical hx

theorem shifted_bound {x : Point d} (hx : x ∈ D.carrier) :
    lap S.shifted x ^ 2 ≤ 9 * (d:ℝ)^4 * M^2 * velocityJet S.u x :=
  pressure_source_sq S.coeff S.smooth (fun i => (S.TJet i).smooth)
    S.pJet.smooth S.physical S.div S.divTime hx

theorem background (D : Domain d) (M : ℝ) (i : Fin d) :
    UniformCoeff D 3 (fun S : Slice D M => S.B i) :=
  ⟨M,fun S => S.coeff i⟩

theorem velocity (D : Domain d) (M : ℝ) (i : Fin d) :
    UniformJet D 3 Slice.K (fun S : Slice D M => S.u i) := by
  refine ⟨1,zero_le_one,fun S => ?_⟩
  rw [one_mul]
  exact S.uJet i

theorem shifted_jet (D : Domain d) (M : ℝ) :
    UniformJet D 3 Slice.K (fun S : Slice D M => S.shifted) := by
  refine uniform_shift (background D M) (velocity D M) ⟨1,zero_le_one,fun S => ?_⟩
  rw [one_mul]
  exact S.pJet

theorem shifted_time_jet (D : Domain d) (M : ℝ) :
    UniformJet D 1 Slice.K (fun S : Slice D M => S.shiftedTime) := by
  refine uniform_shift_time (background D M) (fun i => ⟨M,fun S => S.coeffTime i⟩)
    (velocity D M) (fun i => ⟨1,zero_le_one,fun S => ?_⟩) ⟨1,zero_le_one,fun S => ?_⟩
  · rw [one_mul]
    exact S.TJet i
  rw [one_mul]
  exact S.PJet

theorem wall_bound [NeZero d] (D : Domain d) (M : ℝ) (hη : ContDiff ℝ ∞ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Slice D M, wallError D η S.shifted ≤ C*S.K :=
  (shifted_jet D M).wall hη

/-- A local bound valid uniformly for all the physical slices. -/
theorem local_bound [NeZero d] (M : ℝ) (ho : O.carrier ⊆ D.carrier)
    (hW : W ⊆ D.carrier) (hχ : ContDiff ℝ ∞ χ) (hn : ∀ x, 0 ≤ χ x)
    (hc : ∀ x ∈ O.carrier, χ x = 1) (hs : tsupport χ ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Slice D M, ∃ E : ℝ,
      |vecPair D S.u (pTest χ S.shifted)| ≤ E ∧
      (∫ x, ‖gradient S.shifted x‖^2 ∂O.bulk) +
        (vecPair D S.T (pTest χ S.shifted) + vecPair D S.u (pTest χ S.shiftedTime)) ≤ E ∧
      E^2 ≤ C * velocityObservation D W S.u * S.K :=
  uniform_criterion ho hW hχ hn hc hs (fun S => S.pJet.nonneg)
    (fun i => (background D M i).lower (by decide))
    (fun S i => S.smooth i) (fun S i => (S.TJet i).smooth)
    (shifted_jet D M) (shifted_time_jet D M) (fun S => S.balance)

end Slice

end NavierStokes.Observability.Heat
