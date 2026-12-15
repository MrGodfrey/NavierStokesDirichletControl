module

/-
A choice principle for successive controls. The record of a step (in W)
may contain its whole trajectory, not just the control. The relation R
can vary with the step and need not have a unique output.
-/

@[expose] public section

namespace NavierStokes.Iteration

universe u v

/-- Apply a step rule whose invariant depends on the step number. -/
theorem chain {X : Type u} {W : Type v} {P : Nat → X → Prop} {R : Nat → X → W → X → Prop}
    (step : ∀ j x, P j x → ∃ w y, R j x w y ∧ P (j + 1) y)
    {a : X} (ha : P 0 a) :
    ∃ (x : Nat → X) (w : Nat → W),
      x 0 = a ∧ (∀ j, P j (x j)) ∧ ∀ j, R j (x j) (w j) (x (j + 1)) := by
  have next (j : Nat) (x : {x // P j x}) :
      ∃ q : W × {y // P (j + 1) y}, R j x.val q.1 q.2.val := by
    obtain ⟨w, y, hR, hy⟩ := step j x.val x.property
    exact ⟨(w, ⟨y, hy⟩), hR⟩
  let f := fun j x => Classical.choose (next j x)
  let u : (j : Nat) → {x // P j x} :=
    Nat.rec (motive := fun j => {x // P j x}) ⟨a, ha⟩ (fun j x => (f j x).2)
  exact ⟨fun j => (u j).val, fun j => (f j (u j)).1, rfl,
    fun j => (u j).property, fun j => Classical.choose_spec (next j (u j))⟩

end NavierStokes.Iteration
