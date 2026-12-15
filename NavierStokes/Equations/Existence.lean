module

public import NavierStokes.Energy.GraphTestPhysical
public import NavierStokes.Equations.InteriorImplication
public import NavierStokes.Spaces.HDensity

/-!
# Existence from every admissible homogeneous initial field

These results combine the graph limit, distributional pressure and
the identification of the closure of the energy space with H.
-/

@[expose] public section

open Set

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
  {x : D.Velocity} {a b : ℝ}

include hd in
theorem exists_lerayHopf (hab : a < b) (hx : x ∈ D.H) {f : Force d} (hf : Continuous f) :
    ∃ u, D.LerayHopf x f u a b := by
  let _ : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  exact D.exists_lerayHopf_body hd hab (D.H_subset_closure_V hx) hf

include hd in
theorem exists_free (hab : a < b) (hx : x ∈ D.H) :
    ∃ u : D.Path, D.Free u a b ∧ u a = x := by
  let _ : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  obtain ⟨u,hu⟩ := D.exists_lerayHopf_zero hd hab (D.H_subset_closure_V hx)
  refine ⟨u,?_,hu.initial⟩
  unfold Free
  rwa [hu.initial]

include hd in
theorem initialH1Recovery : D.InitialH1Recovery := (D.localFreeOnV hd).initialH1 hd

end NavierStokes.Domain
