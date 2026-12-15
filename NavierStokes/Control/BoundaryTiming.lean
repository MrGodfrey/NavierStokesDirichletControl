module

public import NavierStokes.Control.ShortTime
import Mathlib.Tactic.Linarith

/-!
# End-time and trace constraints in §16.3

All statements here are reductions. R records a solution segment together
with its control and strong L² continuity at its terminal time. The states
carry the L² metric. V is the zero-trace subspace, N the space with a
normal trace on the permitted patch. The extra predicate will record
membership of the terminal difference in V and a strict H¹ error bound.

The duration chosen by the trace switch may depend on the intermediate
state. We wait *before* the short motion from rest, after both durations
have been selected. This avoids assuming the switch takes a fixed time.
-/

@[expose] public section

open Set

namespace NavierStokes.Control

variable {X : Type*} [PseudoMetricSpace X] {R : ℝ → X → X → Prop}
variable {N V : Set X} {z x : X}

/-- Extend a quantitative approximation on a dense subset, retaining the
stronger requirement whenever the actual target belongs to the subset. -/
theorem extend_target {P : X → Prop} {extra : X → X → ℝ → Prop}
    (denseStep : ∀ y ∈ N, ∀ ε : ℝ, 0 < ε → ∃ u, P u ∧ dist u y < ε ∧ extra u y ε)
    {y : X} (hy : y ∈ closure N) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, P u ∧ dist u y < ε ∧ (y ∈ N → extra u y ε) := by
  by_cases h : y ∈ N
  · obtain ⟨u, hu, he, hmore⟩ := denseStep y h ε hε
    exact ⟨u, hu, he, fun _ => hmore⟩
  obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.mp hy (ε/2) (half_pos hε)
  obtain ⟨u, hu, he, _⟩ := denseStep w hw (ε/2) (half_pos hε)
  rw [dist_comm] at hw'
  exact ⟨u, hu, (dist_triangle u w y).trans_lt (by linarith), fun h' => (h h').elim⟩

/-- Only initial continuity of the reference path is needed for this step.
For each small t, tracking the path from t/2 to t supplies R t z (U t). -/
theorem short_from_rest
    (localPath : ∀ y ∈ V, ∃ b : ℝ, 0 < b ∧ ∃ U : ℝ → X,
      U 0 = y ∧ ContinuousWithinAt U (Icc 0 b) 0 ∧
        ∀ t ∈ Ioc 0 b, U t ∈ V ∧ R t z (U t))
    {w : X} (hw : w ∈ closure V) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < L ∧ ∃ v ∈ V, R t z v ∧ dist v w < ε := by
  obtain ⟨y, hy, hw'⟩ := Metric.mem_closure_iff.mp hw (ε/2) (half_pos hε)
  obtain ⟨b, hb, U, hU, hc, hR⟩ := localPath y hy
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (half_pos hε)
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hL (lt_min hb hδ))
  obtain ⟨htL, ht''⟩ := lt_min_iff.mp ht'
  obtain ⟨htb, htδ⟩ := lt_min_iff.mp ht''
  obtain ⟨hv, hr⟩ := hR t ⟨ht, htb.le⟩
  have hdist : dist t 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht]
  have hu := hd ⟨ht.le, htb.le⟩ hdist
  rw [hU] at hu
  rw [dist_comm] at hw'
  exact ⟨t, ht, htL, U t, hv, hr, (dist_triangle _ y _).trans_lt (by linarith)⟩

/-- A trace switch with a uniform threshold around the projected target.
The time and solution may both depend on v, even on its full H¹ norm. -/
def TraceSwitch (R : ℝ → X → X → Prop) (V N : Set X)
    (project : X → X) (extra : X → X → ℝ → Prop) : Prop :=
  ∀ y ∈ N, ∀ ε L : ℝ, 0 < ε → 0 < L → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ v ∈ V, dist v (project y) < ρ →
      ∃ t : ℝ, 0 < t ∧ t < L ∧ ∃ u, R t v u ∧ dist u y < ε ∧ extra u y ε

/-- Timing implication behind the proof of Theorem 1.2. -/
theorem density_with_trace
    (join : Composes R) (rest : ∀ t : ℝ, 0 < t → R t z z)
    (stop : ∀ t : ℝ, 0 < t → R t x z)
    (localPath : ∀ y ∈ V, ∃ b : ℝ, 0 < b ∧ ∃ U : ℝ → X,
      U 0 = y ∧ ContinuousWithinAt U (Icc 0 b) 0 ∧
        ∀ t ∈ Ioc 0 b, U t ∈ V ∧ R t z (U t))
    (project : X → X) (approx : ∀ y ∈ N, project y ∈ closure V)
    {extra : X → X → ℝ → Prop} (switch : TraceSwitch R V N project extra)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) {y : X} (hy : y ∈ closure N) :
    ∃ u, R T x u ∧ dist u y < ε ∧ (y ∈ N → extra u y ε) := by
  refine extend_target (P := R T x) (extra := extra) ?_ hy hε
  intro w hw η hη
  have hq : 0 < T/4 := by linarith
  obtain ⟨ρ, hρ, changeTrace⟩ := switch w hw η (T/4) hη hq
  obtain ⟨s, hs, hs', v, hv, reach, close⟩ := short_from_rest localPath (approx w hw) hq hρ
  obtain ⟨t, ht, ht', u, finalStep, err, exactTrace⟩ := changeTrace v hv close
  have hold : 0 < T/2-s-t := by linarith
  have half := half_pos hT
  have part := join half hold (stop _ half) (rest _ hold)
  have move := join (add_pos half hold) hs part reach
  have full := join (add_pos (add_pos half hold) hs) ht move finalStep
  rw [show T/2 + (T/2-s-t) + s + t = T by linarith] at full
  exact ⟨u, full, err, exactTrace⟩

end NavierStokes.Control
