module

public import NavierStokes.Control.RampHold
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Switching to the terminal trace with one correction

A single lift moves from the initial value to the target in time `h`,
then stays fixed for time `s`. The energy inequality is used only from
time zero. Shortening both portions makes the coefficient of the
supremum small. The full dissipation then controls the mean on the
second half of the holding interval.
-/

@[expose] public section

open Set

namespace NavierStokes.Control

/-- The reduced time budget enforces smallness of the contribution of
the fixed target, before the incoming norm `K` is known. -/
theorem single_interval_parameters {L ε C₀ C : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (h₀ : 0 ≤ C₀) (hC : 0 ≤ C) (J : ℝ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ F : ℝ, ∃ s : ℝ, 0 < s ∧ s < L/2 ∧ s ≤ 1 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ K : ℝ, ∃ h : ℝ, 0 < h ∧ h < L/2 ∧
        C₀ * (h * (1 + K^4) + s * (1 + J^4)) ≤ 1/4 ∧
        h * (K + K^2)^2 < ρ^2 ∧
        (2*C + 16) * (ρ^2 / s + ξ^2 + s * F^2) < ε := by
  let L' := min L (1 / (4 * (1 + C₀ * (1 + J^4))))
  have hL' : 0 < L' := lt_min hL (by positivity)
  have hL₁ : L' ≤ L := min_le_left _ _
  have hL₂ : L' * (4 * (1 + C₀ * (1 + J^4))) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨ξ, hξ, hf⟩ := switch_parameters hL' hε
    (show 0 ≤ 1 + 4*C₀ by positivity) (show 0 ≤ 2*C + 16 by positivity)
  refine ⟨ξ, hξ, fun F => ?_⟩
  obtain ⟨s, hs, hs', hs1, ρ, hρ, hk⟩ := hf F
  have ht : C₀ * (s * (1 + J^4)) ≤ 1/8 := by
    have hh := mul_le_mul_of_nonneg_right hs'.le
      (by positivity : 0 ≤ 4 * (1 + C₀ * (1 + J^4)))
    linarith only [hh, hs, hL₂]
  refine ⟨s, hs, by linarith only [hs', hL₁], hs1, ρ, hρ, fun K => ?_⟩
  obtain ⟨h, hh, hh', ht', hramp, limit⟩ := hk K
  have ha : C₀ * (h * (1 + K^4)) ≤ 1/8 := by
    linarith only [ht', show 0 ≤ (1 + K^4) * h by positivity]
  refine ⟨h, hh, by linarith only [hh', hL₁], by linarith only [ha, ht],
    hramp, limit 1 (ρ^2) (by norm_num) ?_⟩
  rw [mul_one]
  have hp : 1 ≤ 1 + 4*C₀ := le_add_of_nonneg_right (by positivity)
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ h * (K + K^2)^2)).trans
    (le_mul_of_one_le_left (by positivity) hp)

/-- `E` denotes the kinetic energy, `Q` the integrated dissipation.
No continuity or attainment of the supremum is used. -/
def PrefixEnergy (T A B p : ℝ) (E Q : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, IsLUB (E '' Icc 0 T) M ∧
    ∀ t ∈ Icc 0 T, 0 ≤ E t ∧ 0 ≤ Q t ∧
      E t + Q t ≤ A * M + B + 2 * p * Real.sqrt M

/-- Absorb both the integrated drift coefficient and the work of the
regular residual against the supremum of the correction. -/
theorem prefix_energy_bound {T A B p : ℝ} {E Q : ℝ → ℝ}
    (hT : 0 ≤ T) (hA : A ≤ 1/4) (h : PrefixEnergy T A B p E Q) :
    ∀ t ∈ Icc 0 T, E t + Q t ≤ 2 * B + 8 * p^2 := by
  obtain ⟨M, hM, he⟩ := h
  have h0 : 0 ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT
  have hM0 : 0 ≤ M := (he 0 h0).1.trans (hM.1 (mem_image_of_mem E h0))
  have hy : 2 * p * Real.sqrt M ≤ M / 4 + 4 * p^2 := by
    linarith only [sq_nonneg (Real.sqrt M / 2 - 2 * p), Real.sq_sqrt hM0]
  have hpre : ∀ t ∈ Icc 0 T, E t + Q t ≤ M / 2 + B + 4 * p^2 := by
    intro t ht
    linarith only [(he t ht).2.2, hy, mul_le_mul_of_nonneg_right hA hM0]
  have hsup : M ≤ M / 2 + B + 4 * p^2 := by
    apply hM.2
    rintro _ ⟨t, ht, rfl⟩
    exact (le_add_of_nonneg_right (he t ht).2.1).trans (hpre t ht)
  intro t ht
  linarith only [hpre t ht, hsup]

/-- The bound is for the dissipation of the entire interval divided by
the holding time. The projected velocity error is denoted by `d`. -/
theorem single_interval_mean {s h d ρ K J F C₀ C ξ : ℝ} {E Q : ℝ → ℝ}
    (hs : 0 < s) (hh : 0 < h) (hC : 0 ≤ C) (hd : 0 ≤ d) (hdρ : d ≤ ρ)
    (hA : C₀ * (h * (1 + K^4) + s * (1 + J^4)) ≤ 1/4)
    (hramp : h * (K + K^2)^2 ≤ ρ^2)
    (he : PrefixEnergy (h+s) (C₀ * (h * (1 + K^4) + s * (1 + J^4)))
      (C * (h * (K + K^2)^2 + s * ξ^2)) (d + s * F) E Q) :
    Q (h+s) / s ≤ (2*C + 16) * (ρ^2 / s + ξ^2 + s * F^2) := by
  have ht := (add_pos hh hs).le
  have hstop := right_mem_Icc.mpr ht
  have hbound := prefix_energy_bound ht hA he (h+s) hstop
  obtain ⟨_, _, hpre⟩ := he
  have hd2 := pow_le_pow_left₀ hd hdρ 2
  have hwork : 8 * (d + s * F)^2 ≤ 16 * (ρ^2 + s^2 * F^2) := by
    linarith only [hd2, sq_nonneg (d - s*F)]
  have hh' := mul_le_mul_of_nonneg_left hramp hC
  have hnonneg : 0 ≤ C * s^2 * F^2 := by positivity
  have hsξ : 0 ≤ s * ξ^2 := by positivity
  rw [div_le_iff₀ hs, mul_assoc, add_mul _ _ s, add_mul _ _ s, div_mul_cancel₀ _ hs.ne']
  linarith only [hbound, (hpre (h+s) hstop).1, hwork, hh', hnonneg, hsξ]

/-- A lower bound valid at every good time in the last half costs at
least that bound times the half-length in the total dissipation. -/
def GoodTimeLowerBound (s q : ℝ) (Y : ℝ → ℝ) (G : Set ℝ) : Prop :=
  ∀ m : ℝ, 0 ≤ m → (∀ t ∈ Ioo (s/2) s ∩ G, m ≤ Y t) → (s/2) * m ≤ q

variable {X S : Type*} [PseudoMetricSpace X]

/-- In the application, an element of `S` is a smooth tensor. The
approximation error is measured in the norm controlling the residual in
V', while `F σ` below measures the L² norm of its divergence. -/
def SmoothResidualApprox (N : Set X) (error : X → S → ℝ) : Prop :=
  ∀ y ∈ N, ∀ ξ : ℝ, 0 < ξ → ∃ σ : S, error y σ ≤ ξ

/-- Analytic inputs on one interval. The time in `Y` and `G` is relative
to the start of the hold. The kinetic energy and cumulative dissipation
use time relative to the start of the ramp. A single path is supplied
before choosing a stopping time. Its good endpoints have a trace and a
Poincaré estimate, without a target tolerance in the assumptions. -/
def SingleIntervalSolutions (R : ℝ → X → X → Prop) (V N : Set X)
    (project : X → X) (sameTrace : X → X → Prop) (h1 : X → X → ℝ)
    (error : X → S → ℝ) (F : S → ℝ) : Prop :=
  ∀ y ∈ N, ∃ C₀ C J CP : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧ 0 < CP ∧
    ∀ ξ : ℝ, 0 < ξ → ∀ σ : S, error y σ ≤ ξ → ∀ v ∈ V, ∃ K : ℝ,
      ∀ h s : ℝ, 0 < h → 0 < s → s ≤ 1 →
        ∃ (E Q Y : ℝ → ℝ) (G : Set ℝ) (U : ℝ → X),
          PrefixEnergy (h+s) (C₀ * (h * (1 + K^4) + s * (1 + J^4)))
            (C * (h * (K + K^2)^2 + s * ξ^2)) (dist v (project y) + s * F σ) E Q ∧
          GoodTimeLowerBound s (Q (h+s)) Y G ∧
          ∀ t ∈ Ioo (s/2) s ∩ G, R (h+t) v (U (h+t)) ∧
            sameTrace (U (h+t)) y ∧ h1 (U (h+t)) y ^ 2 ≤ CP^2 * Y t

/-- The projection threshold depends on the target, tolerance and time
budget. The ramp length may depend on the incoming H¹ norm. -/
theorem traceSwitch_of_single_interval {R : ℝ → X → X → Prop} {V N : Set X}
    {project : X → X} {sameTrace : X → X → Prop} {h1 : X → X → ℝ}
    {error : X → S → ℝ} {F : S → ℝ}
    (compare : ∀ u y, sameTrace u y → dist u y ≤ h1 u y)
    (approx : SmoothResidualApprox N error)
    (solve : SingleIntervalSolutions R V N project sameTrace h1 error F) :
    TraceSwitch R V N project (fun u y η => sameTrace u y ∧ h1 u y < η) := by
  intro y hy η L hη hL
  obtain ⟨C₀, C, J, CP, h₀, hC, hCP, sol⟩ := solve y hy
  obtain ⟨ξ, hξ, hf⟩ := single_interval_parameters hL
    (show 0 < η^2 / (4 * CP^2) by positivity) h₀ hC J
  obtain ⟨σ, hσ⟩ := approx y hy ξ hξ
  obtain ⟨s, hs, hsL, hs1, ρ, hρ, hk⟩ := hf (F σ)
  refine ⟨ρ, hρ, fun v hv hd => ?_⟩
  obtain ⟨K, H⟩ := sol ξ hξ σ hσ v hv
  obtain ⟨h, hh, hhL, hA, hr, heps⟩ := hk K
  obtain ⟨E, Q, Y, G, U, he, hmean, hgood⟩ := H h s hh hs hs1
  have hb := (single_interval_mean hs hh hC dist_nonneg hd.le hA hr.le he).trans_lt heps
  have hlow : ∀ m : ℝ, 0 ≤ m → (∀ t ∈ Ioo (s/2) s ∩ G, m ≤ Y t) →
      m/2 ≤ Q (h+s) / s := by
    intro m hm hm'
    rw [le_div_iff₀ hs]
    linarith only [hmean m hm hm']
  obtain ⟨t, ht, hsmall⟩ := good_time hCP hη hb hlow
  obtain ⟨hu, htrace, hgrad⟩ := hgood t ht
  have hclose : h1 (U (h+t)) y < η := by
    by_contra! hge
    exact (hgrad.trans_lt hsmall).not_ge (pow_le_pow_left₀ hη.le hge 2)
  exact ⟨h+t, by linarith only [hh, hs, ht.1.1], by linarith only [hhL, hsL, ht.1.2],
    U (h+t), hu, (compare _ _ htrace).trans_lt hclose, htrace, hclose⟩

end NavierStokes.Control
