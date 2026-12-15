module

public import NavierStokes.Iteration.Chain
public import NavierStokes.Iteration.Schedule

/-!
# Consecutive steps and estimates for `lem:sum`

Translate the initial time to zero. The relation `R t h x w y` can impose
the PDE on [t,t+h], membership of the control in the required support
class, vanishing near both endpoints, and the initial and final traces.
Here we prove the choice and summability conclusions. Passing to a strong
solution across the accumulation time requires additional analysis.
-/

@[expose] public section

open Filter
open scoped Topology

namespace NavierStokes.Iteration.Schedule

variable {L : ℝ} {p C : ℕ → ℝ} (s : Schedule L p C)

/-- Left endpoint of a step. -/
noncomputable def time (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, s.h i

@[simp] theorem time_zero : s.time 0 = 0 := by simp [time]

theorem time_succ (j : ℕ) : s.time (j+1) = s.time j + s.h j :=
  Finset.sum_range_succ _ _

theorem time_strictMono : StrictMono s.time := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [time_succ]
  exact lt_add_of_pos_right _ (s.length j).1

theorem time_nonneg (j : ℕ) : 0 ≤ s.time j := by
  simpa using s.time_strictMono.monotone (Nat.zero_le j)

theorem time_tendsto : Tendsto s.time atTop (𝓝 (∑' j, s.h j)) :=
  s.finite.hasSum.tendsto_sum_nat

theorem time_lt (j : ℕ) : s.time j < ∑' i, s.h i :=
  (s.time_strictMono (Nat.lt_succ_self j)).trans_le
    (s.finite.sum_le_tsum (Finset.range (j+1)) (fun i _ => (s.length i).1.le))

theorem end_lt (j : ℕ) : s.time j + s.h j < L := by
  rw [← time_succ]
  exact (s.time_lt _).trans s.fits

theorem summable_orders {b : ℕ → ℕ → ℝ} (hb : ∀ j k, 0 ≤ b j k)
    (h : ∀ j k, k ≤ s.m j → b j k ≤ s.h j) (k : ℕ) :
    Summable (fun j => b j k) := by
  apply Summable.of_norm_bounded_eventually_nat s.finite
  filter_upwards [s.orders.eventually (eventually_ge_atTop k)] with j hj
  rw [Real.norm_of_nonneg (hb j k)]
  exact h j k hj

/-- Apply a local rule simultaneously at every step. Here `size` measures the
endpoint H¹ norm and `cost k w` can represent the strong norm plus the Cᵏ
norm of the control in the recorded step. The rule need only apply on
subintervals strictly inside the allotted final time. -/
theorem run {X W : Type*} {R : ℝ → ℝ → X → W → X → Prop}
    {size : X → ℝ} {cost : ℕ → W → ℝ}
    (hs : ∀ x, 0 ≤ size x) (hc : ∀ k w, 0 ≤ cost k w)
    (step : ∀ (t h : ℝ) (m : ℕ) (r : ℝ) (x : X),
      0 ≤ t → 0 < h → h ≤ 1 → t + h < L → 0 < r → r < 1 →
      gain (C m) h r (1/8) ≤ 1 → size x ≤ r →
      ∃ w y, R t h x w y ∧ (∀ k ≤ m, cost k w ≤ gain (C m) h r (1/8)) ∧
        size y ≤ gain (C m) h r (1+p m))
    {a : X} (ha : size a ≤ s.r 0) :
    ∃ (x : ℕ → X) (w : ℕ → W),
      x 0 = a ∧ (∀ j, R (s.time j) (s.h j) (x j) (w j) (x (j+1))) ∧
      (∀ j, size (x j) ≤ s.r j) ∧ Tendsto (fun j => size (x j)) atTop (𝓝 0) ∧
      (∀ j k, k ≤ s.m j → cost k (w j) ≤ s.h j) ∧ ∀ k, Summable (fun j => cost k (w j)) := by
  let P := fun j x => size x ≤ s.r j
  let A := fun j x w y => R (s.time j) (s.h j) x w y ∧ ∀ k ≤ s.m j, cost k w ≤ s.h j
  have one (j : ℕ) (x : X) (hx : P j x) : ∃ w y, A j x w y ∧ P (j+1) y := by
    obtain ⟨w, y, hR, hw, hy⟩ := step _ _ _ _ x (s.time_nonneg j)
      (s.length j).1 (s.length j).2 (s.end_lt j) (s.radius j).1 (s.radius j).2
      ((s.small j).trans (s.length j).2) hx
    exact ⟨w, y, ⟨hR, fun k hk => (hw k hk).trans (s.small j)⟩, hy.trans (s.improve j)⟩
  obtain ⟨x, w, hx, hP, hA⟩ := chain (P := P) (R := A) one ha
  refine ⟨x, w, hx, fun j => (hA j).1, hP, ?_, fun j => (hA j).2, ?_⟩
  · exact squeeze_zero (fun j => hs (x j)) (fun j => (hP j).trans (s.radius_le j))
      s.finite.tendsto_atTop_zero
  · exact s.summable_orders (b := fun j k => cost k (w j)) (fun j k => hc k (w j))
      (fun j => (hA j).2)

end NavierStokes.Iteration.Schedule
