module

public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Good stopping times for an energy solution

Subtract a continuous primitive of the work from the squared norm, then
take the supremum over the remaining interval. The resulting envelope is
monotone and touches the corrected energy at all good initial times. It
can have only countably many discontinuities. This gives strong continuity
at almost every good time, using weak continuity and the energy inequality
for every later time. The initial time needs only a one-sided estimate.
-/

@[expose] public section

open Set

namespace NavierStokes.Energy

/-- The supremum to the right, including the point itself. -/
noncomputable def upperTail (f : ℝ → ℝ) (b t : ℝ) : ℝ := sSup (f '' Icc t b)

variable {a b t : ℝ} {f : ℝ → ℝ}

theorem tail_bounded (hf : ∀ t ∈ Icc a b, f t ≤ f a) (hat : a ≤ t) :
    BddAbove (f '' Icc t b) := by
  refine ⟨f a, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hf x ⟨hat.trans hx.1, hx.2⟩

theorem le_upperTail (hf : ∀ t ∈ Icc a b, f t ≤ f a) (ht : t ∈ Icc a b) :
    f t ≤ upperTail f b t :=
  le_csSup (tail_bounded hf ht.1) (mem_image_of_mem f (left_mem_Icc.mpr ht.2))

theorem upperTail_at_good (ht : t ≤ b) (h : ∀ x ∈ Icc t b, f x ≤ f t) :
    upperTail f b t = f t := by
  apply le_antisymm
  · refine csSup_le ((nonempty_Icc.mpr ht).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  · exact le_upperTail h (left_mem_Icc.mpr ht)

theorem antitoneOn_upperTail (hf : ∀ t ∈ Icc a b, f t ≤ f a) :
    AntitoneOn (upperTail f b) (Icc a b) := by
  intro x hx y hy hxy
  exact csSup_le_csSup (tail_bounded hf hx.1) ((nonempty_Icc.mpr hy.2).image _)
    (image_mono (Icc_subset_Icc hxy le_rfl))

variable {X : Type*} [PseudoMetricSpace X] {u : ℝ → X}
  {E : X → ℝ} {P : X → X → ℝ} {G : ℝ → ℝ}

/-- Hilbert-space argument in terms of the polarization identity. -/
theorem strong_of_touching {S : Set ℝ} {U : ℝ → ℝ}
    (polar : ∀ x y : X, dist x y ^ 2 = E x + E y - 2 * P x y)
    (weak : ContinuousWithinAt (fun x => P (u x) (u t)) S t)
    (hc : ContinuousWithinAt U S t)
    (hU : ∀ x ∈ S, E (u x) ≤ U x) (ht : U t = E (u t)) :
    ContinuousWithinAt u S t := by
  let D := fun x => U x + E (u t) - 2 * P (u x) (u t)
  have hD : ContinuousWithinAt D S t :=
    (hc.add continuousWithinAt_const).sub (weak.const_mul 2)
  have hd : D t = 0 := by
    dsimp only [D]
    rw [ht, ← polar, dist_self, zero_pow (by decide)]
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp hD (ε^2) (by positivity)
  refine ⟨δ, hδ, fun x hx hxt => ?_⟩
  have hh := h hx hxt
  rw [hd, Real.dist_eq, sub_zero] at hh
  have hu := (le_abs_self _).trans_lt hh
  dsimp only [D] at hu
  by_contra! hε'
  have hsq := pow_le_pow_left₀ hε.le hε' 2
  rw [polar] at hsq
  linarith only [hU x hx, hu, hsq]

/-- Starting times from which an upper bound holds give strong
continuity from the right, including at the original initial time. -/
theorem strong_right_of_energy
    (polar : ∀ x y : X, dist x y ^ 2 = E x + E y - 2 * P x y)
    (weak : ContinuousWithinAt (fun x => P (u x) (u a)) (Icc a b) a)
    (hc : ContinuousWithinAt G (Icc a b) a)
    (energy : ∀ x ∈ Icc a b, E (u x) - G x ≤ E (u a) - G a) :
    ContinuousWithinAt u (Icc a b) a := by
  refine strong_of_touching (U := fun x => E (u a) - G a + G x)
    polar weak (continuousWithinAt_const.add hc) ?_ (by simp)
  intro x hx
  exact sub_le_iff_le_add.mp (energy x hx)

/-- The exceptional set is countable *among good starting times*.
The excluded nongood starting times are handled by the a.e. hypothesis
in the energy inequality, independently of this countability argument. -/
theorem countable_bad_good_times
    (polar : ∀ x y : X, dist x y ^ 2 = E x + E y - 2 * P x y)
    (weak : ∀ y, ContinuousOn (fun x => P (u x) y) (Icc a b))
    (hc : ContinuousOn G (Icc a b))
    (energy : ∀ x ∈ Icc a b, E (u x) - G x ≤ E (u a) - G a) :
    {t | t ∈ Icc a b ∧ (∀ x ∈ Icc t b, E (u x) - G x ≤ E (u t) - G t) ∧
      ¬ContinuousWithinAt u (Icc a b) t}.Countable := by
  let f := fun x => E (u x) - G x
  have hf : ∀ x ∈ Icc a b, f x ≤ f a := energy
  apply (antitoneOn_upperTail hf).countable_not_continuousWithinAt.mono
  rintro t ⟨ht, good, bad⟩
  refine ⟨ht, fun h => bad ?_⟩
  refine strong_of_touching (U := fun x => upperTail f b x + G x)
    polar (weak (u t) t ht) (h.add (hc t ht)) ?_ ?_
  · intro x hx
    exact sub_le_iff_le_add.mp (le_upperTail hf hx)
  · rw [upperTail_at_good (f := f) ht.2 good]
    simp [f]

end NavierStokes.Energy
