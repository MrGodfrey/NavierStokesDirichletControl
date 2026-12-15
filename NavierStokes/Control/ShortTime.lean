module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-!
# Prescribing the terminal time without first reaching zero

Here R t x y is intended to mean that a strong trajectory on a time
interval of length t joins x to y with a smooth internal control supported
in the prescribed open box. We use the H¹ metric on the state space V.
R may be multivalued, and we only require continuity at the rest state.

This is the control-theoretic part of the alternative proof of Lemma 7.2(ii).
The analytic assumptions are explicit, in particular the arbitrarily short
motion in Proposition 2.1, stability of a fixed last segment, small free
evolution for bounded durations, and concatenation of strong trajectories.
-/

@[expose] public section

namespace NavierStokes.Control

variable {X : Type*} [PseudoMetricSpace X]

/-- A relation admitting concatenation of positive-duration pieces. -/
def Composes (R : ℝ → X → X → Prop) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 < s → 0 < t → ∀ ⦃x y z⦄, R s x y → R t y z → R (s+t) x z

/-- The duration is chosen after the target and the tolerance. -/
def ShortApprox (R : ℝ → X → X → Prop) (x y : X) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε →
    ∃ t : ℝ, 0 < t ∧ t < L ∧ ∃ u, R t x u ∧ dist u y < ε

/-- Perturb only the initial state of a fixed last segment. The radius
can depend on the chosen positive length, target and accuracy. -/
def StableFrom (R : ℝ → X → X → Prop) (z : X) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃y⦄, R t z y → ∀ ε : ℝ, 0 < ε →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x, dist x z < ρ → ∃ u, R t x u ∧ dist u y < ε

/-- Stability over all possible waiting times. In the application the
witnesses are supplied by restricting a small free strong solution. -/
def CanWaitNear (R : ℝ → X → X → Prop) (z : X) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ x, dist x z < ρ → ∀ t : ℝ, 0 < t → t ≤ T → ∃ u, R t x u ∧ dist u z < ε

/-- Fix the final control first. Perturb its input by a small free
trajectory over exactly the unused time after the first short motion. -/
theorem prescribed_time {R : ℝ → X → X → Prop} {x z y : X}
    (join : Composes R) (start : ShortApprox R x z) (finish : ShortApprox R z y)
    (stable : StableFrom R z) (wait : CanWaitNear R z)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ u, R T x u ∧ dist u y < ε := by
  obtain ⟨s, hs, hsT, b, hb, hb'⟩ := finish T hT (ε/2) (half_pos hε)
  obtain ⟨ρ, hρ, tail⟩ := stable hs hb (ε/2) (half_pos hε)
  obtain ⟨δ, hδ, middle⟩ := wait T hT ρ hρ
  obtain ⟨r, hr, hrT, a, ha, ha'⟩ := start (T-s) (sub_pos.mpr hsT) δ hδ
  have hw : 0 < T - s - r := sub_pos.mpr hrT
  obtain ⟨c, hc, hc'⟩ := middle a ha' (T-s-r) hw (by linarith)
  obtain ⟨u, hu, hu'⟩ := tail c hc'
  refine ⟨u, ?_, (dist_triangle u b y).trans_lt (by linarith)⟩
  have total := join (add_pos hr hw) hs (join hr hw ha hc) hu
  rwa [show r + (T - s - r) + s = T by linarith] at total

/-- The small free solution need only be constructed on one interval
of length T. No uniform-in-time controllability premise is needed. -/
theorem canWaitNear_of_path {R : ℝ → X → X → Prop} {z : X}
    (free : ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x, dist x z < ρ → ∃ u : ℝ → X, u 0 = x ∧
        ∀ t : ℝ, 0 < t → t ≤ T → R t x (u t) ∧ dist (u t) z < ε) :
    CanWaitNear R z := by
  intro T hT ε hε
  obtain ⟨ρ, hρ, h⟩ := free T hT ε hε
  refine ⟨ρ, hρ, fun x hx t ht htT => ?_⟩
  obtain ⟨u, _, hu⟩ := h x hx
  exact ⟨u t, hu t ht htT⟩

/-- An initial rough segment may finish at any sufficiently early
regular time. Its choice can precede the choice of the last control.
The variable `freeStart` records the specific uncontrolled initial segment to be kept. -/
theorem prescribed_after_prefix {R : ℝ → X → X → Prop} {z y : X}
    (join : Composes R) (finish : ShortApprox R z y)
    (stable : StableFrom R z) (wait : CanWaitNear R z)
    (freeStart : ℝ → X → Prop)
    (regular : ∀ L : ℝ, 0 < L → ∃ t : ℝ, 0 < t ∧ t < L ∧
      ∃ x, freeStart t x ∧ ShortApprox R x z)
    {τ T ε : ℝ} (hτ : 0 < τ) (hτT : τ < T) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < τ ∧ ∃ x u, freeStart t x ∧ R (T-t) x u ∧ dist u y < ε := by
  obtain ⟨t, ht, htτ, x, hpre, hstart⟩ := regular τ hτ
  obtain ⟨u, hu, hu'⟩ := prescribed_time join hstart finish stable wait
    (sub_pos.mpr (htτ.trans hτT)) hε
  exact ⟨t, ht, htτ, x, u, hpre, hu, hu'⟩

end NavierStokes.Control
