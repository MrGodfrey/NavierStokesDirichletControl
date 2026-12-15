module

public import NavierStokes.Control.BoundaryTiming
public import NavierStokes.Control.Switch
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From the ramp and holding estimates to trace switching

The rate of change of the boundary data is allowed to be unbounded as the
ramp duration goes to zero. The projection radius must be chosen first.
The criterion below only needs a mean inequality over good stopping times
in the second half of the holding interval. In the application these times
come from the almost-everywhere energy inequality and strong continuity.
-/

@[expose] public section

open Set

namespace NavierStokes.Control

theorem exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1/2) : Real.exp x ≤ 2 := by
  have h : 1 / 2 ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-x)]
  rw [← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  linarith

/-- This version accepts the actual exponential from the ramp estimate. -/
theorem ramp_hold_parameters {L ε C Cy : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hC : 0 ≤ C) (hy : 0 ≤ Cy) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ F : ℝ, ∃ s : ℝ, 0 < s ∧ s < L/2 ∧ s ≤ 1 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ K : ℝ, ∃ h : ℝ, 0 < h ∧ h < L/2 ∧
        ∀ Z : ℝ, Z ≤ C * Real.exp (C * (1 + K^4) * h) * (ρ^2 + h * (K + K^2)^2) →
          Cy * (Z / s + ξ^2 + s * F^2) < ε := by
  obtain ⟨ξ, hξ, hf⟩ := switch_parameters hL hε hC hy
  refine ⟨ξ, hξ, fun F => ?_⟩
  obtain ⟨s, hs, hsL, hs1, ρ, hρ, hk⟩ := hf F
  refine ⟨s, hs, hsL, hs1, ρ, hρ, fun K => ?_⟩
  obtain ⟨h, hh, hhL, he, _, hz⟩ := hk K
  exact ⟨h, hh, hhL, fun Z => hz _ Z (exp_le_two_of_le_half he.le)⟩

/-- If a lower bound for the squared gradient on good times costs
at least half that lower bound in the full mean, then a good time
exists with small H¹ error. No continuity of the gradient is needed. -/
theorem good_time {s M CP η : ℝ} (hCP : 0 < CP) (hη : 0 < η)
    (hM : M < η^2 / (4 * CP^2)) {Y : ℝ → ℝ} {G : Set ℝ}
    (mean : ∀ m : ℝ, 0 ≤ m → (∀ t ∈ Ioo (s/2) s ∩ G, m ≤ Y t) → m/2 ≤ M) :
    ∃ t ∈ Ioo (s/2) s ∩ G, CP^2 * Y t < η^2 := by
  by_contra! bad
  have h := mean (η^2 / CP^2) (by positivity) fun t ht =>
    (div_le_iff₀ (by positivity : 0 < CP^2)).mpr (by rw [mul_comm]; exact bad t ht)
  rw [lt_div_iff₀ (by positivity : 0 < 4 * CP^2)] at hM
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by positivity : 0 < CP^2)] at h
  linarith only [hM, h, sq_nonneg η]

variable {X : Type*} [PseudoMetricSpace X]

/-- Analytical inputs to the terminal switching argument. The quantity
Z bounds the ramp endpoint, Y the squared gradient of the correction.
The set G excludes exceptional times. At each good time the endpoint
must have the required trace and satisfy the spatial Poincaré estimate.
The choice of F represents the V' decomposition of the fixed residual. -/
def RampHoldEstimates (R : ℝ → X → X → Prop) (V N : Set X)
    (project : X → X) (extra : X → X → ℝ → Prop) : Prop :=
  ∀ y ∈ N, ∃ C Cy CP : ℝ, 0 ≤ C ∧ 0 ≤ Cy ∧ 0 < CP ∧
    ∀ ξ : ℝ, 0 < ξ → ∃ F : ℝ, ∀ v ∈ V, ∃ K : ℝ,
      ∀ h s : ℝ, 0 < h → 0 < s → s ≤ 1 →
        ∃ (Z : ℝ) (Y : ℝ → ℝ) (G : Set ℝ),
          Z ≤ C * Real.exp (C * (1 + K^4) * h) *
            (dist v (project y)^2 + h * (K + K^2)^2) ∧
          (∀ m : ℝ, 0 ≤ m → (∀ t ∈ Ioo (s/2) s ∩ G, m ≤ Y t) →
            m/2 ≤ Cy * (Z / s + ξ^2 + s * F^2)) ∧
          ∀ t ∈ Ioo (s/2) s ∩ G, ∃ u, R (h+t) v u ∧
            ∀ η : ℝ, 0 < η → CP^2 * Y t < η^2 → dist u y < η ∧ extra u y η

/-- The bound for the incoming state is needed only after choosing
the radius and holding time. This is the order needed for Theorem 1.2. -/
theorem traceSwitch_of_ramp_hold {R : ℝ → X → X → Prop} {V N : Set X}
    {project : X → X} {extra : X → X → ℝ → Prop}
    (e : RampHoldEstimates R V N project extra) :
    TraceSwitch R V N project extra := by
  intro y hy η L hη hL
  obtain ⟨C, Cy, CP, hC, hCy, hCP, dec⟩ := e y hy
  obtain ⟨ξ, hξ, hf⟩ := ramp_hold_parameters hL
    (show 0 < η^2 / (4 * CP^2) by positivity) hC hCy
  obtain ⟨F, info⟩ := dec ξ hξ
  obtain ⟨s, hs, hsL, hs1, ρ, hρ, choose⟩ := hf F
  refine ⟨ρ, hρ, fun v hv hd => ?_⟩
  obtain ⟨K, est⟩ := info v hv
  obtain ⟨h, hh, hhL, limit⟩ := choose K
  obtain ⟨Z, Y, G, ramp, hold, endpt⟩ := est h s hh hs hs1
  have bound := limit Z (ramp.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (pow_le_pow_left₀ dist_nonneg hd.le 2) _) (by positivity)))
  obtain ⟨t, ht, small⟩ := good_time hCP hη bound hold
  obtain ⟨u, hu, hu'⟩ := endpt t ht
  exact ⟨h+t, by linarith [ht.1.1], by linarith [ht.1.2], u, hu, hu' η hη small⟩

end NavierStokes.Control
