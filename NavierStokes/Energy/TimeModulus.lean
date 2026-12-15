module

public import NavierStokes.Energy.TimeWork
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform temporal equicontinuity of the physical mass pairings
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Common time modulus, uniform also on the unit ball of the test space. -/
def PairingEquicontinuous (j : V → H) (U : ℕ → ℝ → H) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n s t, s ∈ Icc a b → t ∈ Icc a b →
    dist s t < δ → ∀ z : V, ‖z‖ ≤ 1 →
      dist ⟪j z, U n s⟫ ⟪j z, U n t⟫ < ε

theorem abs_change_le {a b K ε C : ℝ} (hε : 0 < ε) {p r : ℝ → ℝ}
    (hp : AbsolutelyContinuousOnInterval p a b)
    (hr : IntervalIntegrable r volume a b) (hr₀ : ∀ t, 0 ≤ r t) (hC : (∫ t in a..b, r t) ≤ C)
    (hd : ∀ᵐ t, t ∈ Icc a b → |deriv p t| ≤ K + ε * r t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (p s) (p t) ≤ K * dist s t + ε * C := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this ht hs (le_of_not_ge hst)
  have hsub := uIcc_subset_Icc hs ht
  have he := (hp.mono (hsub.trans Icc_subset_uIcc)).integral_deriv_eq_sub
  have hri := hr.mono_set (hsub.trans Icc_subset_uIcc)
  have hbound : ∀ᵐ x, x ∈ Ioc s t → ‖deriv p x‖ ≤ K + ε * r x := by
    filter_upwards [hd] with x hx hm
    exact hx (hsub (Icc_subset_uIcc (Ioc_subset_Icc_self hm)))
  have hi := intervalIntegral.norm_integral_le_of_norm_le hst hbound
    (intervalIntegrable_const.add (hri.const_mul ε))
  have hir := intervalIntegral.integral_mono_interval hs.1 hst ht.2
    (Eventually.of_forall hr₀) hr
  rw [he, intervalIntegral.integral_add intervalIntegrable_const (hri.const_mul ε),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_comm _ K] at hi
  rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hir.trans hC) hε.le) _)

theorem pairing_ac {a b : ℝ} {u : ℝ → H} (h : AbsolutelyContinuousOnInterval u a b) (z : H) :
    AbsolutelyContinuousOnInterval (fun t => ⟪z, u t⟫) a b :=
  (innerSL ℝ z).lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem small_modulus {ε C : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ K : ℝ, 0 ≤ K → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, x < δ → K * x + η * C < ε := by
  let η := ε / (2 * (|C| + 1))
  have hη : 0 < η := by unfold η; positivity
  have he : η * C < ε / 2 := by
    have h : η * (2 * (|C| + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h, hη, mul_le_mul_of_nonneg_left (le_abs_self C) hη.le]
  refine ⟨η, hη, fun K hK => ⟨ε / (2 * (K + 1)), by positivity, fun x hx => ?_⟩⟩
  have hh := mul_le_mul_of_nonneg_left hx.le hK
  have hd : ε / (2 * (K + 1)) * (2 * (K + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith only [he, hh, hd, (by positivity : 0 < ε / (2 * (K + 1)))]

end NavierStokes.Energy.Galerkin

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} (D : Domain d) {a b ν : ℝ} {f : ℝ → D.VDual} {y : D.Velocity}
  {hd : d = 2 ∨ d = 3} {n : ℕ} {u : ℝ → D.trial n}

theorem trial_pair (n : ℕ) (z : D.VGraph) (x : D.trial n) :
    ⟪D.VEmbed z, D.VEmbed (D.trialLift n x)⟫ = ⟪D.trialDatum n (D.VEmbed z), x⟫ := by
  have h := D.spectral.orth n (D.VEmbed z) x
  rw [inner_sub_left, sub_eq_zero] at h
  rw [D.trialLift_image]
  exact h

theorem pairing_energy_bound (hab : a ≤ b) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) (h : D.SolvesFree hd ν f a b y n u) :
    (∫ t in a..b, ‖D.trialLift n (u t)‖ ^ 2 + ‖f t‖ ^ 2) ≤
      D.freeBudget ν a b f y / (ν / D.graphFactor) + ∫ t in a..b, ‖f t‖ ^ 2 := by
  have hu := D.free_graph_bound h hab hν hf
  rw [lpNorm_two_sq hab (D.free_lift_L2 h)] at hu
  rw [intervalIntegral.integral_add (interval_norm_sq hab (D.free_lift_L2 h))
    (D.VDual_sq_integrable hab hf)]
  exact add_le_add_left hu _

theorem pairing_change (hab : a ≤ b) {K η C : ℝ} (hη : 0 < η)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) (h : D.SolvesFree hd ν f a b y n u)
    (Z : D.trial n)
    (hC : (∫ t in a..b, ‖D.trialLift n (u t)‖ ^ 2 + ‖f t‖ ^ 2) ≤ C)
    (hk : ∀ t ∈ Icc a b,
      |-ν * ⟪(D.trialLift n Z).val.snd, (D.trialLift n (u t)).val.snd⟫ -
        D.trilinear hd (D.trialLift n (u t)) (D.trialLift n (u t)) (D.trialLift n Z) +
        f t (D.trialLift n Z)| ≤ K + η * (‖D.trialLift n (u t)‖ ^ 2 + ‖f t‖ ^ 2))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist ⟪Z, u s⟫ ⟪Z, u t⟫ ≤ K * dist s t + η * C := by
  have h₁ := interval_norm_sq hab (D.free_lift_L2 h)
  have h₂ := D.VDual_sq_integrable hab hf
  refine abs_change_le (p := fun t => ⟪Z, u t⟫) hη
    (pairing_ac h.ac Z) (h₁.add h₂) (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    hC ?_ hs ht
  filter_upwards [h.test] with τ hτ hmem
  rw [(hτ hmem Z).deriv]
  exact hk τ hmem

set_option maxHeartbeats 600000 in
/-- The same modulus works at every stage and for every unit graph test. -/
theorem free_pairing_equicontinuous (hab : a ≤ b) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) {w : ∀ n, ℝ → D.trial n}
    (h : ∀ n, D.SolvesFree hd ν f a b y n (w n)) :
    PairingEquicontinuous (V := D.VGraph) (H := D.Velocity) D.VEmbed
      (fun n t => D.VEmbed (D.trialLift n (w n t))) a b := by
  let C := D.freeBudget ν a b f y / (ν / D.graphFactor) + ∫ t in a..b, ‖f t‖ ^ 2
  intro ε hε
  obtain ⟨η, hη, hm⟩ := small_modulus (C := C) hε
  obtain ⟨K, hK, hk⟩ := D.test_rhs_absorb hd (ν := ν)
    (Real.sqrt_nonneg (D.freeBudget ν a b f y)) hη
  obtain ⟨δ, hδ, hd'⟩ := hm K hK
  refine ⟨δ, hδ, fun n s t hs ht hst z hz => ?_⟩
  let Z := D.trialDatum n (D.VEmbed z)
  rw [D.trial_pair, D.trial_pair]
  refine lt_of_le_of_lt (D.pairing_change hab hη hf (h n) Z
    (D.pairing_energy_bound hab hν hf (h n)) ?_ hs ht) (hd' _ hst)
  intro τ hmem
  exact hk _ _ _ (D.free_velocity_bound (h n) hν hf τ hmem) ((D.spectral.norm n z).trans hz)

end NavierStokes.Domain
