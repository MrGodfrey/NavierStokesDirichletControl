module

/-
Endpoint cancellation in a finite chain of weak formulations. For a
fixed test field, take `trace j` to be the pairing at the j-th time and
`bulk j` the signed integral over the j-th subinterval.
-/

@[expose] public section

namespace NavierStokes.Iteration

universe u

/-- All interior traces cancel. The last term is retained explicitly
because it must tend to zero before taking the infinite sum. -/
theorem cancel_traces {E : Type u} [Add E] [Zero E]
    [Std.Associative ((· + ·) : E → E → E)]
    [Std.LawfulLeftIdentity ((· + ·) : E → E → E) 0]
    [Std.LawfulRightIdentity ((· + ·) : E → E → E) 0]
    {trace bulk : Nat → E} (step : ∀ j, bulk j + trace (j+1) = trace j) (n : Nat) :
    ((List.range n).map bulk).sum + trace n = trace 0 := by
  induction n with
  | zero => exact Std.LawfulLeftIdentity.left_id (op := (· + ·)) (trace 0)
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Std.Associative.assoc (op := (· + ·)), step n]
    exact ih

end NavierStokes.Iteration
