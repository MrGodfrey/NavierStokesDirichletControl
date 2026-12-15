module

public import NavierStokes.Energy.DriftForce
public import NavierStokes.Energy.VariableFeedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform force estimates for a drift from L⁴ to the dual of V

An arbitrarily small graph contribution absorbs the drift into viscosity.
Grönwall controls the time integral of mass, and thus the total force,
without imposing any smallness of the interval or the drift norm.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
  {a b ν : ℝ} {B : ℝ → D.Drift} {g : ℝ → D.VDual}

private theorem scaled_four_absorb {X E Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (J : X →L[ℝ] E) (K : X →L[ℝ] Y)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ w : X, ‖w‖ = 1 → ‖J w‖ < δ → M * ‖K w‖ ^ 2 ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : X, M * ‖K z‖ ^ 2 ≤ ε * ‖z‖ ^ 2 + C * ‖J z‖ ^ 2 := by
  obtain ⟨δ,hδ,h⟩ := h
  let C := M * ‖K‖ ^ 2 / δ ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  have hunit (w : X) (hw : ‖w‖ = 1) : M * ‖K w‖ ^ 2 ≤ ε + C * ‖J w‖ ^ 2 := by
    rcases lt_or_ge ‖J w‖ δ with hs | hs
    · exact (h w hw hs).trans (le_add_of_nonneg_right (by positivity))
    have hk : ‖K w‖ ≤ ‖K‖ := by simpa only [hw,mul_one] using K.le_opNorm w
    calc
      _ ≤ M * ‖K‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk 2) hM
      _ = C * δ ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')).symm
      _ ≤ C * ‖J w‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hs 2) hC
      _ ≤ _ := le_add_of_nonneg_left hε.le
  refine ⟨C,hC,fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have hr := norm_pos_iff.mpr hz
  let w := ‖z‖⁻¹ • z
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖z‖⁻¹ • z from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hr.ne']
  have he : ‖z‖ • w = z := smul_inv_smul₀ hr.ne' z
  have hj (A : X →L[ℝ] E) : ‖A z‖ = ‖z‖ * ‖A w‖ := by
    simpa only [map_smul,norm_smul,Real.norm_of_nonneg hr.le] using
      congrArg (fun x => ‖A x‖) he.symm
  have hk : ‖K z‖ = ‖z‖ * ‖K w‖ := by
    simpa only [map_smul,norm_smul,Real.norm_of_nonneg hr.le] using
      congrArg (fun x => ‖K x‖) he.symm
  rw [hj J,hk]
  nlinarith only [mul_le_mul_of_nonneg_right (hunit w hw) (sq_nonneg ‖z‖)]

theorem VEmbedFour_sq_absorb {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : D.VGraph, M * ‖D.VEmbedFour hd z‖ ^ 2 ≤
      ε * ‖z‖ ^ 2 + C * ‖D.VEmbed z‖ ^ 2 := by
  apply scaled_four_absorb D.VEmbed (D.VEmbedFour hd) hM hε
  let A := fun r : ℝ => interpolationConst d * r ^ (1 - (d : ℝ)/4)
  have ha : 0 < 1 - (d : ℝ)/4 := by rcases hd with rfl | rfl <;> norm_num
  have hc : Continuous A := continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr ha.le))
  have hf : Continuous (fun s => M * A s ^ 2) := continuous_const.mul (hc.pow 2)
  have h0 : M * A 0 ^ 2 = 0 := by simp [A,Real.zero_rpow ha.ne']
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    ((hf.tendsto 0).eventually (gt_mem_nhds (h0.trans_lt hε)))
  refine ⟨δ,hδ,fun w hw hs => ?_⟩
  have he : ‖w.val.snd‖ ≤ 1 := (WithLp.norm_snd_le D.Velocity w.val).trans_eq hw
  have hk : ‖D.VEmbedFour hd w‖ ≤ A ‖D.VEmbed w‖ :=
    (D.VEmbedFour_interpolation hd w).trans
      (mul_le_of_le_one_right (mul_nonneg (interpolationConst_nonneg d)
        (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_le_one (norm_nonneg _) he (by positivity)))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk 2) hM).trans
    (hnear (y := ‖D.VEmbed w‖) (by simpa using hs)).le

private theorem affine_sq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : ℝ → X →L[ℝ] Y}
    (hA : ContinuousOn A (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ (f : Y) (x : X),
      ‖f + A t x‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + M * ‖x‖ ^ 2 := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  refine ⟨2 * M ^ 2,by positivity,fun t ht f x => ?_⟩
  have he : ‖f + A t x‖ ≤ ‖f‖ + M * ‖x‖ :=
    (norm_add_le _ _).trans (add_le_add_right (((A t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))) _)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2, sq_nonneg (‖f‖ - M * ‖x‖)]

/-- The squared load on every V datum, with arbitrarily small graph coefficient. -/
theorem driftForce_sq_le (hB : ContinuousOn B (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ (f : D.VDual) (z : D.VGraph),
      ‖f + B t (D.VEmbedFour hd z)‖ ^ 2 ≤
        2 * ‖f‖ ^ 2 + ε * ‖z‖ ^ 2 + C * ‖D.VEmbed z‖ ^ 2 := by
  obtain ⟨M,hM,hb⟩ := affine_sq (X := D.VelocityFour) (Y := D.VDual) hB
  obtain ⟨C,hC,h⟩ := D.VEmbedFour_sq_absorb hd hM hε
  refine ⟨C,hC,fun t ht f z => ?_⟩
  rw [add_assoc]
  exact (hb t ht f _).trans (add_le_add_right (h z) _)

private theorem mass_integral_le {m : ℝ → ℝ} (hab : a ≤ b)
    (hm : ContinuousOn m (Icc a b)) {K A : ℝ}
    (h : ∀ t ∈ Icc a b, m t ≤ K * (∫ s in a..t, m s) + A) :
    (∫ t in a..b, m t) ≤ gronwallBound 0 K A (b - a) := by
  let H := Set.IccExtend hab ((Icc a b).domRestrict m)
  have hc : Continuous H := (continuousOn_iff_continuous_domRestrict.mp hm).Icc_extend'
  have he (t) (ht : t ∈ Icc a b) : H t = m t := Set.IccExtend_of_mem hab _ ht
  have hi (t) (ht : t ∈ Icc a b) : (∫ s in a..t, H s) = ∫ s in a..t, m s :=
    intervalIntegral.integral_congr fun s hs => he s (uIcc_subset_Icc (left_mem_Icc.mpr hab) ht hs)
  let P := fun t => ∫ s in a..t, H s
  have hd (t) : HasDerivAt P (H t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hp : Continuous P := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  rw [← hi b (right_mem_Icc.mpr hab)]
  refine le_gronwallBound_of_liminf_deriv_right_le (f := P) (f' := H) hp.continuousOn
    (fun t _ _ hr => (hd t).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [P]) (fun t ht => ?_) b (right_mem_Icc.mpr hab)
  have ht' := Ico_subset_Icc_self ht
  unfold P
  rw [hi t ht',he t ht']
  exact h t ht'

private theorem drift_absorb {q F G C M R m Y : ℝ} (hq : 0 < q) (hm : 0 ≤ m)
    (hr : 0 ≤ R) (he : m + q * R ≤ Y + F / q)
    (hf : F ≤ 2 * G + q ^ 2 / 2 * R + C * M) :
    F ≤ q * Y + 4 * G + 2 * C * M ∧
    m ≤ (2 * C / q) * M + (2 * q * Y + 4 * G) / q := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hq] at he
  have hu : F ≤ q * Y + 4 * G + 2 * C * M := by
    nlinarith only [he,hf,mul_nonneg hm hq.le]
  refine ⟨hu,?_⟩
  rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ hq]
  nlinarith only [he,hu,mul_nonneg (sq_nonneg q) hr]

private def forceUpper (q C Y G T : ℝ) : ℝ :=
  q * Y + 4 * G + 2 * C * gronwallBound 0 (2 * C / q) ((2 * q * Y + 4 * G) / q) T

private theorem force_integral_le {F G R m : ℝ → ℝ} {q C Y : ℝ}
    (hab : a ≤ b) (hq : 0 < q) (hC : 0 ≤ C)
    (hf : IntervalIntegrable F volume a b) (hg : IntervalIntegrable G volume a b)
    (hr : IntervalIntegrable R volume a b) (hm : ContinuousOn m (Icc a b))
    (hg' : ∀ s, 0 ≤ G s) (hr' : ∀ s, 0 ≤ R s) (hm' : ∀ s, 0 ≤ m s)
    (he : ∀ t ∈ Icc a b, m t + q * (∫ s in a..t, R s) ≤ Y + (∫ s in a..t, F s) / q)
    (h : ∀ s ∈ Icc a b, F s ≤ 2 * G s + q ^ 2 / 2 * R s + C * m s) :
    (∫ s in a..b, F s) ≤ forceUpper q C Y (∫ s in a..b, G s) (b - a) := by
  let G₀ := ∫ s in a..b, G s
  have hprefix (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ s in a..t, F s) ≤ q * Y + 4 * G₀ + 2 * C * (∫ s in a..t, m s) ∧
      m t ≤ (2 * C / q) * (∫ s in a..t, m s) + (2 * q * Y + 4 * G₀) / q := by
    apply drift_absorb hq (hm' t) (intervalIntegral.integral_nonneg ht.1
      (fun s _ => hr' s)) (he t ht)
    have ht' := uIcc_subset_Icc (left_mem_Icc.mpr hab) ht
    have hs := ht'.trans Icc_subset_uIcc
    have hh := (hg.mono_set hs).const_mul 2
    have hk := (hr.mono_set hs).const_mul (q ^ 2 / 2)
    have hj := ((hm.mono ht').intervalIntegrable (μ := volume)).const_mul C
    have hi := intervalIntegral.integral_mono_on ht.1 (hf.mono_set hs)
      ((hh.add hk).add hj) (fun s hs => h s ⟨hs.1,hs.2.trans ht.2⟩)
    rw [intervalIntegral.integral_add (hh.add hk) hj,
      intervalIntegral.integral_add hh hk,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
    have hG : (∫ s in a..t, G s) ≤ G₀ :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall hg') hg
    linarith only [hi,hG]
  have hs := mass_integral_le hab hm (fun t ht => (hprefix t ht).2)
  exact (hprefix b (right_mem_Icc.mpr hab)).1.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity)) _)

private theorem norm_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → StrongDual ℝ E}
    (hab : a ≤ b) (hu : MemLp u 2 (volume.restrict (Icc a b))) {C : ℝ}
    (h : (∫ t in a..b, ‖u t‖ ^ 2) ≤ C) :
    lpNorm u 2 (timeMeasure a b) ≤ Real.sqrt C := by
  rw [timeMeasure,Measure.restrict_congr_set Ioo_ae_eq_Icc]
  apply Real.le_sqrt_of_sq_le
  rw [lpNorm_two_sq hab hu]
  exact h

/-- Uniform load bound for all finite Galerkin solutions in the prescribed drift. -/
theorem driftForce_bound (hab : a ≤ b) (hν : 0 < ν)
    (hB : ContinuousOn B (Icc a b)) (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (y : D.Velocity) :
    ∃ C : ℝ, ∀ (n : ℕ) (u : ℝ → D.trial n), D.SolvesFree hd ν
      (D.driftForce hd B g (fun t => D.trialLift n (u t))) a b y n u →
      lpNorm (D.driftForce hd B g (fun t => D.trialLift n (u t))) 2 (timeMeasure a b) ≤ C := by
  let q := ν / D.graphFactor
  have hq : 0 < q := div_pos hν D.graphFactor_pos
  obtain ⟨C,hC,h⟩ := D.driftForce_sq_le hd hB (show 0 < q ^ 2 / 2 by positivity)
  refine ⟨Real.sqrt (forceUpper q C (‖y‖ ^ 2) (∫ s in a..b, ‖g s‖ ^ 2) (b - a)),
    fun n u hu => ?_⟩
  let v := fun t => D.trialLift n (u t)
  let f := D.driftForce hd B g v
  have hv : MemLp v 2 (volume.restrict (Icc a b)) := D.free_lift_L2 hu
  have hf : MemLp f 2 (volume.restrict (Icc a b)) := D.driftForce_mem hd hB hg hv
  have hfa := D.VDual_sq_integrable hab hf
  have hga := D.VDual_sq_integrable hab hg
  have hra := interval_norm_sq (E := D.VGraph) (u := v) hab hv
  have hma := (D.free_continuous hu).norm.pow 2
  have hpre (t) (ht : t ∈ Icc a b) := D.free_prefix hu hν hf ht
  have hi := force_integral_le hab hq hC hfa hga hra hma
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hpre
  have hh (s : ℝ) (hs : s ∈ Icc a b) := h s hs (g s) (D.trialLift n (u s))
  simp only [D.trialLift_image] at hh
  have hsq := hi hh
  exact norm_integral_le (E := D.VGraph) (u := f) hab hf hsq

end NavierStokes.Domain
