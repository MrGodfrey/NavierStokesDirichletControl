module

public import NavierStokes.Iteration.Steps

/-!
# Continuous concatenation up to the accumulation time

The half-open cells assign each shared endpoint to its earlier interval.
For trajectories, the sole compatibility requirement there is equality
of the two traces. The same pasting function can be used for integrands
that have no compatible point values.
-/

@[expose] public section

open Set Filter
open scoped Topology Function

namespace NavierStokes.Iteration.Schedule

variable {L : ℝ} {p C : ℕ → ℝ} (s : Schedule L p C)

noncomputable def stop : ℝ := ∑' j, s.h j

noncomputable def cell (j : ℕ) : Set ℝ := Ioc (s.time j) (s.time (j+1))

theorem stop_pos : 0 < s.stop := by simpa [stop] using s.time_lt 0

theorem cell_disjoint : Pairwise (Disjoint on s.cell) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hi.2.trans (s.time_strictMono.monotone h))) hj.1
  · exact (not_lt_of_ge (hj.2.trans (s.time_strictMono.monotone h))) hi.1

theorem cell_subset (j : ℕ) : s.cell j ⊆ Ioo 0 s.stop :=
  fun _ ht => ⟨(s.time_nonneg _).trans_lt ht.1, ht.2.trans_lt (s.time_lt _)⟩

theorem iUnion_cell : (⋃ j, s.cell j) = Ioo 0 s.stop := by
  refine Subset.antisymm (iUnion_subset s.cell_subset) ?_
  intro t ht
  obtain ⟨n, hn⟩ := (s.time_tendsto.eventually (lt_mem_nhds ht.2)).exists
  by_contra h
  have H (i : ℕ) : s.time i < t := by
    induction i with
    | zero => simpa using ht.1
    | succ i ih =>
      exact lt_of_not_ge fun hi => h (mem_iUnion.mpr ⟨i, ih, hi⟩)
  exact (H n).not_ge hn.le

variable {E : Type*} [NormedAddCommGroup E] (u : ℕ → ℝ → E)

/-- Extend constantly to the left of the initial time, and by zero from
the accumulation time onward. -/
noncomputable def paste (t : ℝ) : E := by
  classical
  exact if h : ∃ j, t ∈ s.cell j then u h.choose t else if t ≤ 0 then u 0 0 else 0

theorem paste_cell (j : ℕ) : EqOn (s.paste u) (u j) (s.cell j) := by
  intro t ht
  have h : ∃ i, t ∈ s.cell i := ⟨j, ht⟩
  have eq : h.choose = j := by
    by_contra hn
    exact Set.disjoint_left.mp (s.cell_disjoint hn) h.choose_spec ht
  rw [paste, dite_eq_left h, eq]

theorem paste_before {t : ℝ} (ht : t ≤ 0) : s.paste u t = u 0 0 := by
  have h : ¬∃ j, t ∈ s.cell j := fun ⟨j, hj⟩ => (s.cell_subset j hj).1.not_ge ht
  rw [paste, dite_eq_right h, ite_eq_left ht]

theorem paste_after {t : ℝ} (ht : s.stop ≤ t) : s.paste u t = 0 := by
  have h : ¬∃ j, t ∈ s.cell j := fun ⟨j, hj⟩ => (s.cell_subset j hj).2.not_ge ht
  rw [paste, dite_eq_right h, ite_eq_right (s.stop_pos.trans_le ht).not_ge]

variable {u}
variable (join : ∀ j, u j (s.time (j+1)) = u (j+1) (s.time (j+1)))
  (cont : ∀ j, ContinuousOn (u j) (Icc (s.time j) (s.time (j+1))))
  (bound : ∀ j, ∀ t ∈ Icc (s.time j) (s.time (j+1)), ‖u j t‖ ≤ s.h j)

include join in
theorem paste_closed (j : ℕ) : EqOn (s.paste u) (u j) (Icc (s.time j) (s.time (j+1))) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h
  · cases j with
    | zero => rw [time_zero, paste_before s u le_rfl]
    | succ j =>
      exact (s.paste_cell u j ⟨s.time_strictMono (Nat.lt_succ_self j), le_rfl⟩).trans (join j)
  · exact s.paste_cell u j ⟨h, ht.2⟩

include join cont bound in
theorem continuous_paste : Continuous (s.paste u) := by
  have finite_part (j : ℕ) : ContinuousOn (s.paste u) (Iic (s.time j)) := by
    induction j with
    | zero =>
      rw [time_zero]
      exact continuousOn_const.congr (fun _ ht => s.paste_before u ht)
    | succ j ih =>
      rw [← Iic_union_Icc_eq_Iic (s.time_strictMono (Nat.lt_succ_self j)).le]
      exact ih.union_of_isClosed ((cont j).congr (s.paste_closed join j)) isClosed_Iic isClosed_Icc
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_or_ge t s.stop with ht | ht
  · obtain ⟨n, hn⟩ := (s.time_tendsto.eventually (lt_mem_nhds ht)).exists
    exact (finite_part n).continuousAt (Iic_mem_nhds hn)
  · rw [Metric.continuousAt_iff', s.paste_after u ht]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (s.finite.tendsto_atTop_zero.eventually (gt_mem_nhds hε))
    filter_upwards [Ioi_mem_nhds ((s.time_lt N).trans_le ht)] with x hx
    rw [dist_zero_right]
    rcases lt_or_ge x s.stop with hx' | hx'
    · have H : x ∈ ⋃ j, s.cell j := by
        rw [s.iUnion_cell]
        exact ⟨(s.time_nonneg N).trans_lt hx, hx'⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp H
      have hNj : N ≤ j := le_of_not_gt fun h =>
        (not_lt_of_ge (hj.2.trans (s.time_strictMono.monotone h))) hx
      rw [s.paste_cell u j hj]
      exact (bound j x ⟨hj.1.le, hj.2⟩).trans_lt (hN j hNj)
    · rwa [s.paste_after u hx', norm_zero]

end NavierStokes.Iteration.Schedule
