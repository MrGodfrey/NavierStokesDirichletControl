module

public import NavierStokes.Potential.MotionPotential
public import NavierStokes.Potential.WallGlobal

/-! # Existence of a return flow covering any compact subset of the fluid -/

@[expose] public section

open Set

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)

/-- Return-flow lemma of §2.2, allowing arbitrary nonempty open control
and target sets within the fluid. -/
theorem returnMotion (hd : 1 < d) {B C K : Set (Point d)}
    (hB : D.IsInteriorControl B) (hC : D.IsInteriorControl C)
    (hK : IsCompact K) (hs : K ⊆ D.carrier) : Nonempty (D.ReturnMotion B C K) :=
  D.wallEvolution.returnMotion hd hB hC hK hs

end NavierStokes.Domain
