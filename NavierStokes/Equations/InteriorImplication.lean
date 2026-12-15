module

public import NavierStokes.Spaces.VDensity
public import NavierStokes.Energy.FixedTest

/-!
# From scalar interior tracking to the full terminal density theorem

The only premise in the final implication is the statement of Theorem
1.3. The early H¹ approximation follows for every free Leray–Hopf
trajectory from a V datum by testing against that datum. No separate
short-time strong existence theorem is used.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace NavierStokes

namespace Domain
variable {d : ℕ} {D : Domain d}

theorem dense_graph_tests [NeZero d] (D : Domain d) (w : D.VGraph) :
    w ∈ closure {z : D.VGraph | D.VEmbed z ∈ D.smoothSolenoidal} := by
  obtain ⟨v,hv,h⟩ := D.VGraph_smooth_approx w
  exact mem_closure_iff_seq_limit.mpr ⟨v,fun n => (hv n).2,h⟩

theorem LerayHopf.early_H1 (hd : d = 2 ∨ d = 3)
    {T L ε : ℝ} {u : D.Path} {y : D.Velocity} (hy : y ∈ D.V)
    (hu : D.LerayHopf y 0 u 0 T) (hT : 0 < T) (hL : 0 < L) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 L, t < T ∧ D.SmallH1 (u t - y) ε := by
  let _ : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  obtain ⟨w,rfl⟩ := (D.range_VEmbed.symm ▸ hy : y ∈ range D.VEmbed)
  exact hu.initial_return hd hT (D.dense_graph_tests w) hL hε

theorem LocalFreeOnV.initialH1 (hd : d = 2 ∨ d = 3)
    (free : D.LocalFreeOnV) : D.InitialH1Recovery := by
  let _ : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  exact free.recover hd D.dense_graph_tests

end Domain

/-- The complete implication Theorem 1.3 → Theorem 1.4. -/
theorem Targets.InteriorTracking.density (track : Targets.InteriorTracking) :
    Targets.InteriorDensity :=
  Targets.interiorDensity_of_tracking track fun _ hd D =>
    (track.localFreeOnV hd D).initialH1 hd

end NavierStokes
