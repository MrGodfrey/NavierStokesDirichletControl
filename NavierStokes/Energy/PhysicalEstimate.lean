module

public import NavierStokes.Energy.PhysicalBalance
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform mass and graph estimates for free finite-stage flows
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace NavierStokes.Energy.Galerkin

variable {E : Type*} [NormedAddCommGroup E] {a b : ℝ}

theorem continuous_memLp_two {u : ℝ → E} (h : ContinuousOn u (Icc a b)) :
    MemLp u 2 (volume.restrict (Icc a b)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) M
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hM))

theorem interval_norm_sq {u : ℝ → E} (hab : a ≤ b)
    (hu : MemLp u 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun s => ‖u s‖ ^ 2) volume a b := by
  have hu' : MemLp u (↑(2 : ℕ)) (volume.restrict (Icc a b)) := by simpa
  have hi : IntegrableOn (fun s => ‖u s‖ ^ 2) (Icc a b) := hu'.integrable_norm_pow (by decide)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hi.mono_set Ioc_subset_Icc_self)

theorem lpNorm_two_sq {u : ℝ → E} (hab : a ≤ b)
    (hu : MemLp u 2 (volume.restrict (Icc a b))) :
    lpNorm u 2 (volume.restrict (Icc a b)) ^ 2 = ∫ t in a..b, ‖u t‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hu.aestronglyMeasurable,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

theorem integrated_coercivity {W Z R F : ℝ → ℝ} {A B q ν : ℝ}
    (hab : a ≤ b) (hW : IntervalIntegrable W volume a b)
    (hZ : IntervalIntegrable Z volume a b) (hR : IntervalIntegrable R volume a b)
    (hF : IntervalIntegrable F volume a b)
    (hbal : B + 2 * ν * (∫ s in a..b, Z s) = A + 2 * (∫ s in a..b, W s))
    (hwork : ∀ s ∈ Icc a b, 2 * W s ≤ q * R s + F s / q)
    (hco : ∀ s ∈ Icc a b, q * R s ≤ ν * Z s) :
    B + q * (∫ s in a..b, R s) ≤ A + (∫ s in a..b, F s) / q := by
  have h₁ := intervalIntegral.integral_mono_on hab (hW.const_mul 2)
    ((hR.const_mul q).add (hF.div_const q)) hwork
  have h₂ := intervalIntegral.integral_mono_on hab (hR.const_mul q) (hZ.const_mul ν) hco
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hR.const_mul q)
    (hF.div_const q), intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at h₁
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h₂
  linarith only [h₁, h₂, hbal]

end NavierStokes.Energy.Galerkin

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} (D : Domain d) {a b ν : ℝ} {f : ℝ → D.VDual}
  {n : ℕ} {y : D.Velocity} {u : ℝ → D.trial n} {hd : d = 2 ∨ d = 3}

theorem free_lift_continuous (h : D.SolvesFree hd ν f a b y n u) :
    ContinuousOn (fun t => D.trialLift n (u t)) (Icc a b) :=
  (D.trialLift n).continuous.comp_continuousOn (D.free_continuous h)

theorem free_lift_L2 (h : D.SolvesFree hd ν f a b y n u) :
    MemLp (fun t => D.trialLift n (u t)) 2 (volume.restrict (Icc a b)) :=
  continuous_memLp_two (D.free_lift_continuous h)

theorem VDual_work {q : ℝ} (hq : 0 < q) (F : D.VDual) (x : D.VGraph) :
    2 * F x ≤ q * ‖x‖ ^ 2 + ‖F‖ ^ 2 / q := by
  have he : F x ≤ ‖F‖ * ‖x‖ := (le_abs_self _).trans (F.le_opNorm x)
  rw [← sub_le_iff_le_add', le_div_iff₀ hq]
  nlinarith only [sq_nonneg (q * ‖x‖ - ‖F‖), mul_le_mul_of_nonneg_right he hq.le]

theorem trial_coercive [NeZero d] (hν : 0 < ν) (x : D.VGraph) :
    ν / D.graphFactor * ‖x‖ ^ 2 ≤ ν * ‖x.val.snd‖ ^ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ D.graphFactor_pos, mul_assoc, mul_comm _ D.graphFactor]
  exact mul_le_mul_of_nonneg_left (D.VGraph_coercive x) hν.le

theorem VDual_sq_integrable (hab : a ≤ b) (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume a b := by
  have h := interval_norm_sq (E := D.VGraph) hab (D.VRiesz_L2 hf)
  simp only [D.VRiesz_norm] at h
  exact h

/-- Sharp mass initial coefficient and a graph bound uniform in the cutoff. -/
theorem free_prefix (h : D.SolvesFree hd ν f a b y n u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u t‖ ^ 2 + (ν / D.graphFactor) * (∫ s in a..t, ‖D.trialLift n (u s)‖ ^ 2) ≤
      ‖y‖ ^ 2 + (∫ s in a..t, ‖f s‖ ^ 2) / (ν / D.graphFactor) := by
  let : NeZero d := ⟨by rcases hd with hd | hd <;> simp [hd]⟩
  have hab := ht.1.trans ht.2
  have ha := left_mem_Icc.mpr hab
  obtain ⟨hw, hbal⟩ := D.free_balance h ha ht
  have hsub := uIcc_subset_Icc ha ht
  have hZ := ((D.free_gradient_continuous h).mono hsub).intervalIntegrable (μ := volume)
  have hR : IntervalIntegrable (fun s => ‖D.trialLift n (u s)‖ ^ 2) volume a t :=
    ContinuousOn.intervalIntegrable (((D.free_lift_continuous h).norm.pow 2).mono hsub)
  have hF := (D.VDual_sq_integrable hab hf).mono_set (hsub.trans Icc_subset_uIcc)
  have hq := div_pos hν D.graphFactor_pos
  have h₀ : ‖u a‖ ≤ ‖y‖ := by
    rw [h.initial]
    exact D.spectral.data_norm n y
  exact (integrated_coercivity ht.1 hw hZ hR hF hbal
    (fun s _ => D.VDual_work hq (f s) (D.trialLift n (u s)))
    (fun s _ => D.trial_coercive hν (D.trialLift n (u s)))).trans
      (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) h₀ 2) _)

/-- Common bound for all finite stages, expressed only in the input data. -/
def freeBudget (ν a b : ℝ) (f : ℝ → D.VDual) (y : D.Velocity) : ℝ :=
  ‖y‖ ^ 2 + (∫ t in a..b, ‖f t‖ ^ 2) / (ν / D.graphFactor)

theorem free_mass_bound (h : D.SolvesFree hd ν f a b y n u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u t‖ ^ 2 ≤ D.freeBudget ν a b f y := by
  have hab := ht.1.trans ht.2
  have hq := div_pos hν D.graphFactor_pos
  have hpos : 0 ≤ ∫ s in a..t, ‖D.trialLift n (u s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  refine ((le_add_of_nonneg_right (mul_nonneg hq.le hpos)).trans
    (D.free_prefix h hν hf ht)).trans ?_
  rw [freeBudget]
  have hF := D.VDual_sq_integrable hab hf
  have h₁ := hF.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
  have h₂ := hF.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ht))
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  exact add_le_add_right (div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg ht.2 (fun _ _ => sq_nonneg _))) hq.le) _

theorem free_graph_bound (h : D.SolvesFree hd ν f a b y n u) (hab : a ≤ b) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    lpNorm (fun t => D.trialLift n (u t)) 2 (volume.restrict (Icc a b)) ^ 2 ≤
      D.freeBudget ν a b f y / (ν / D.graphFactor) := by
  rw [lpNorm_two_sq hab (D.free_lift_L2 h), freeBudget,
    le_div_iff₀ (div_pos hν D.graphFactor_pos), mul_comm]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans
    (D.free_prefix h hν hf (right_mem_Icc.mpr hab))

end NavierStokes.Domain
