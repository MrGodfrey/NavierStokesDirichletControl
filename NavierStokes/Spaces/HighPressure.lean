module

public import NavierStokes.Spaces.HighComponent

/-! Iterated tangential regularity for the Stokes pressure. -/

@[expose] public section

namespace NavierStokes.Domain.High

variable {d : ℕ} {D : Domain d} {T : Dist D} {n : ℕ}

/-- All ordered tangential derivatives of a pressure up to n belong to L². -/
def PGrad : ℕ → Dist D → Prop
  | 0, T => Reg 0 T
  | n+1, T => Reg 0 T ∧ ∀ a, Tangent D a → PGrad n (act a T)

theorem pGrad_zero : PGrad 0 T ↔ Reg 0 T := Iff.rfl

theorem pGrad_succ : PGrad (n+1) T ↔ Reg 0 T ∧ ∀ a, Tangent D a → PGrad n (act a T) :=
  Iff.rfl

theorem PGrad.base (h : PGrad n T) : Reg 0 T := by
  cases n with
  | zero => exact h
  | succ n => exact (pGrad_succ.mp h).1

theorem PGrad.diff (h : PGrad (n+1) T) {a : Field d} (ha : Tangent D a) :
    PGrad n (act a T) := (pGrad_succ.mp h).2 _ ha

theorem PGrad.lower (h : PGrad (n+1) T) : PGrad n T := by
  induction n generalizing T with
  | zero => exact h.base
  | succ n ih => exact ⟨h.base,fun _ ha => ih (h.diff ha)⟩

end NavierStokes.Domain.High
