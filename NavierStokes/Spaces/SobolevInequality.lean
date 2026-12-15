module

public import NavierStokes.Spaces.Poincare
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Gagliardo–Nirenberg on the zero-trace space

Apply the critical Sobolev inequality with exponent d/2 to the scalar field
‖u‖^(4/d). In both dimensions Hölder leaves exactly the L² norms of u and
its derivative. Only the Euclidean domain contributes to the constant.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology NNReal ENNReal

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem opNorm_le_sum_axis (A : Point d →L[ℝ] E) :
    ‖A‖ ≤ ∑ i, ‖A (axis i)‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro h
  conv_lhs => rw [← sum_axis h, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le h i) (norm_nonneg _)

theorem eLpNorm_fderiv_of_represents (D : Domain d) {z : D.Jet E} {f : Point d → E}
    (hf : D.Represents z f) (hs : tsupport f ⊆ D.carrier) :
    eLpNorm (fderiv ℝ f) 2 volume ≤ ENNReal.ofReal (d * ‖z.snd‖) := by
  let a (i : Fin d) := fun x : Point d => ‖fderiv ℝ f x (axis i)‖
  have hi (i : Fin d) : eLpNorm (a i) 2 volume ≤ ENNReal.ofReal ‖z.snd‖ := by
    have hg := D.zeroExtend_ae_eq (hf.2.2 i) (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport f from fun h => hx (hs h))]
      rfl)
    rw [eLpNorm_congr_ae (show a i =ᵐ[volume] (fun x => ‖D.zeroExtend (z.snd i) x‖)
      from hg.symm.fun_comp norm), eLpNorm_norm _ (Lp.aestronglyMeasurable _),
      ← Lp.eNorm_def, ← ofReal_norm, D.zeroExtend.norm_map]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ _)
  refine (eLpNorm_mono_ae (g := ∑ i, a i)
    (hf.1.continuous_fderiv (by simp)).aestronglyMeasurable ?_).trans
    ((eLpNorm_sum_le (by norm_num)).trans ((Finset.sum_le_sum (fun i _ => hi i)).trans ?_))
  · filter_upwards with x
    rw [Finset.sum_apply]
    exact (opNorm_le_sum_axis _).trans (Real.le_norm_self _)
  · simp [ENNReal.ofReal_mul, nsmul_eq_mul]

private theorem eLpNorm_norm_power_deriv {f : Point d → E} (hf : ContDiff ℝ 1 f)
    {a : ℝ} (ha : 1 < a) {p q : ℝ≥0∞} (hp : 0 < p)
    [q.HolderTriple 2 p] (hq : q * ENNReal.ofReal (a - 1) = 2) :
    eLpNorm (fderiv ℝ (fun x => ‖f x‖ ^ a)) p volume ≤
      ENNReal.ofReal a * (eLpNorm f 2 volume ^ (a - 1) * eLpNorm (fderiv ℝ f) 2 volume) := by
  let u := fun x => ‖f x‖ ^ (a - 1)
  have ha' : 0 < a - 1 := sub_pos.mpr ha
  have ha0 : 0 < a := zero_lt_one.trans ha
  refine (eLpNorm_mono_ae (g := (a • u) • fderiv ℝ f)
    ((hf.norm_rpow ha).continuous_fderiv one_ne_zero).aestronglyMeasurable ?_).trans ?_
  · filter_upwards with x
    simp only [Pi.smul_apply, norm_smul, Pi.smul_apply', u, Real.norm_of_nonneg ha0.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact norm_fderiv_norm_rpow_le (hf.differentiable one_ne_zero) ha

  · refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := a • u) (f := fderiv ℝ f)
      (p := q) (q := 2) hp).trans ?_
    rw [eLpNorm_const_smul a u, ← ofReal_norm, Real.norm_of_nonneg ha0.le]
    unfold u
    rw [eLpNorm_norm_rpow f hf.continuous.aestronglyMeasurable ha', hq, mul_assoc]

private theorem sobolev_exponents (hd : d = 2 ∨ d = 3) :
    ∃ q : ℝ≥0, (q : ℝ≥0∞).HolderTriple 2 ((d / 2 : ℝ≥0) : ℝ≥0∞) ∧
        (q : ℝ≥0∞) * ENNReal.ofReal (4 / d - 1) = 2 := by
  let q : ℝ≥0 := if d = 2 then 2 else 6
  have hq : q ≠ 0 := by rcases hd with rfl | rfl <;> norm_num [q]
  have hp : (d / 2 : ℝ≥0) ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  refine ⟨q, ⟨?_⟩, ?_⟩
  · rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_inv hq, ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_add, ← ENNReal.coe_inv hp, ENNReal.coe_inj, ← NNReal.coe_inj]
    rcases hd with rfl | rfl <;> norm_num [q]
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    rcases hd with rfl | rfl <;> norm_num [q]

/-- An explicit dimension-only bound, allowing the sum-of-columns estimate. -/
def interpolationConst (d : ℕ) : ℝ :=
  ((eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Point d)) (d / 2 : ℝ) : ℝ)
    * (4 / d) * d) ^ ((d : ℝ) / 4)

theorem interpolationConst_nonneg (d : ℕ) : 0 ≤ interpolationConst d := by
  unfold interpolationConst
  positivity

theorem eLpNorm_four_smooth (hd : d = 2 ∨ d = 3)
    {f : Point d → E} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    eLpNorm f 4 volume ^ (4 / d : ℝ) ≤
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Point d)) (d / 2 : ℝ) *
      (ENNReal.ofReal (4 / d) * (eLpNorm f 2 volume ^ ((4 / d : ℝ) - 1) *
        eLpNorm (fderiv ℝ f) 2 volume)) := by
  obtain ⟨q, hq, hq'⟩ := sobolev_exponents hd
  let p : ℝ≥0 := d / 2
  have ha : 1 < (4 / d : ℝ) := by rcases hd with rfl | rfl <;> norm_num
  have hp : 1 ≤ p := by
    rw [← NNReal.coe_le_coe]
    rcases hd with rfl | rfl <;> norm_num [p]
  have hn : 0 < Module.finrank ℝ (Point d) := by
    rw [finrank_euclideanSpace_fin]
    rcases hd with rfl | rfl <;> norm_num
  have hv := hf.norm_rpow ha
  have hv' := hc.norm.rpow_const (zero_lt_one.trans ha).ne'
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume hv hv' (p' := (d : ℝ≥0)) hp hn (by
    rw [finrank_euclideanSpace_fin]
    rcases hd with rfl | rfl <;> norm_num [p])
  have he : (d : ℝ≥0∞) * ENNReal.ofReal (4 / d) = 4 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    rcases hd with rfl | rfl <;> norm_num
  rw [eLpNorm_norm_rpow f hf.continuous.aestronglyMeasurable (zero_lt_one.trans ha),
    ENNReal.coe_natCast, he, show (p : ℝ) = d / 2 by simp [p]] at h
  exact h.trans (mul_le_mul_right (eLpNorm_norm_power_deriv hf ha
    (p := (p : ℝ≥0∞)) (by exact_mod_cast zero_lt_one.trans_le hp) hq') _)

/-- Estimate on the original domain for a compactly supported smooth jet. -/
theorem eLpNorm_four_compact (D : Domain d) (hd : d = 2 ∨ d = 3)
    {z : D.Jet E} (hz : z ∈ D.compactJets E) :
    eLpNorm z.fst 4 D.bulk ≤
      ENNReal.ofReal (interpolationConst d * ‖z.fst‖ ^ (1 - (d : ℝ) / 4) *
        ‖z.snd‖ ^ ((d : ℝ) / 4)) := by
  obtain ⟨f, hf, hc, hs⟩ := hz
  have hu := D.zeroExtend_ae_eq hf.2.1 (fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))
  have h := eLpNorm_four_smooth hd (hf.1.of_le (by simp)) hc
  have ha : 0 ≤ (4 / d : ℝ) - 1 := by rcases hd with rfl | rfl <;> norm_num
  have hb : 0 ≤ (d : ℝ) / 4 := by positivity
  rw [← eLpNorm_congr_ae hu (p := 2), ← Lp.eNorm_def, ← ofReal_norm, D.zeroExtend.norm_map,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha] at h
  have he := h.trans (mul_le_mul_right (mul_le_mul_right
    (mul_le_mul_right (D.eLpNorm_fderiv_of_represents hf hs) _) _) _)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at he
  have he' := ENNReal.rpow_le_rpow he hb
  rw [← ENNReal.rpow_mul, show (4 / d : ℝ) * (d / 4) = 1 by
    rcases hd with rfl | rfl <;> norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hb] at he'
  rw [eLpNorm_congr_ae hf.2.1]
  refine (eLpNorm_mono_measure f (Measure.restrict_le_self (s := D.carrier))).trans
    (he'.trans_eq (congrArg ENNReal.ofReal ?_))
  unfold interpolationConst
  rw [show ∀ a b c e : ℝ, a * (b * (c * (d * e))) = a * b * d * c * e
        from fun _ _ _ _ => by ac_rfl,
    Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
    show ((4 / d : ℝ) - 1) * (d / 4) = 1 - d / 4 by
      rcases hd with rfl | rfl <;> norm_num]

variable (D : Domain d)

/-- A continuous majorant for the Lᵖ norm on the core persists on the
Sobolev closure. Fatou only needs a subsequence of the values. -/
theorem eLpNorm_le_closure_of_compact {p : ℝ≥0∞} {B : D.Jet E → ℝ}
    (hB : Continuous B)
    (hcore : ∀ z ∈ D.compactJets E, eLpNorm z.fst p D.bulk ≤ ENNReal.ofReal (B z))
    {z : D.Jet E} (hz : z ∈ closure (D.compactJets E)) :
    eLpNorm z.fst p D.bulk ≤ ENNReal.ofReal (B z) := by
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp hz
  have hv : Tendsto (fun n => (w n).fst) atTop (𝓝 z.fst) :=
    ((WithLp.continuous_fst _ _ _).tendsto z).comp ht
  obtain ⟨k, hk, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have he : Tendsto (fun n => ENNReal.ofReal (B (w (k n)))) atTop (𝓝 (ENNReal.ofReal (B z))) :=
    ((ENNReal.continuous_ofReal.comp hB).tendsto z).comp (ht.comp hk.tendsto_atTop)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n => ⇑(w (k n)).fst)
    (fun _ => Lp.aestronglyMeasurable _) z.fst (Lp.aestronglyMeasurable _) ha).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall fun n => hcore _ (hw (k n)))).trans_eq
    he.liminf_eq

theorem eLpNorm_four_closure (hd : d = 2 ∨ d = 3)
    {z : D.Jet E} (hz : z ∈ closure (D.compactJets E)) :
    eLpNorm z.fst 4 D.bulk ≤
      ENNReal.ofReal (interpolationConst d * ‖z.fst‖ ^ (1 - (d : ℝ) / 4) *
        ‖z.snd‖ ^ ((d : ℝ) / 4)) := by
  have ha : 0 ≤ 1 - (d : ℝ) / 4 := by rcases hd with rfl | rfl <;> norm_num
  exact D.eLpNorm_le_closure_of_compact
    (B := fun w => interpolationConst d * ‖w.fst‖ ^ (1 - (d : ℝ) / 4) * ‖w.snd‖ ^ ((d : ℝ) / 4))
    ((continuous_const.mul ((WithLp.continuous_fst _ _ _).norm.rpow_const
      (fun _ => Or.inr ha))).mul ((WithLp.continuous_snd _ _ _).norm.rpow_const
        (fun _ => Or.inr (by positivity))))
    (fun _ => D.eLpNorm_four_compact hd) hz

theorem memLp_four_H10 (hd : d = 2 ∨ d = 3) {u : D.Bulk E} (hu : D.H10 u) :
    MemLp u 4 D.bulk := by
  obtain ⟨_, _, hc⟩ := hu
  exact (D.eLpNorm_four_closure hd hc).trans_lt
    ENNReal.ofReal_lt_top

/-- Interpolation for the actual weak gradient, with the scale-invariant exponents. -/
theorem interpolation_H10 [CompleteSpace E] (hd : d = 2 ∨ d = 3)
    {u : D.Bulk E} {g : D.Derivs E} (hu : D.H10 u) (hg : D.HasGrad u g) :
    lpNorm u 4 D.bulk ≤ interpolationConst d * ‖u‖ ^ (1 - (d : ℝ) / 4) *
      ‖g‖ ^ ((d : ℝ) / 4) := by
  obtain ⟨q, hq, hc⟩ := hu
  rw [hq.unique hg] at hc
  have hC := interpolationConst_nonneg d
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (D.eLpNorm_four_closure hd hc)).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem memLp_four_V (hd : d = 2 ∨ d = 3) (v : D.VSpace) :
    MemLp (v : D.Velocity) 4 D.bulk :=
  D.memLp_four_H10 hd (show (v : D.Velocity) ∈ D.V from v.property).2

theorem interpolation_V (hd : d = 2 ∨ d = 3) (v : D.VSpace) :
    lpNorm (v : D.Velocity) 4 D.bulk ≤ interpolationConst d *
      ‖(v : D.Velocity)‖ ^ (1 - (d : ℝ) / 4) * ‖D.VGradient v‖ ^ ((d : ℝ) / 4) :=
  D.interpolation_H10 hd (show (v : D.Velocity) ∈ D.V from v.property).2
    (D.hasGrad_VGradient v)

/-- Sobolev constant obtained by Poincaré on the zero-trace space. -/
def sobolevFourConst : ℝ :=
  interpolationConst d * Metric.diam D.carrier ^ (1 - (d : ℝ) / 4)

theorem sobolevFourConst_nonneg : 0 ≤ D.sobolevFourConst :=
  mul_nonneg (interpolationConst_nonneg _) (Real.rpow_nonneg Metric.diam_nonneg _)

theorem sobolev_four_H10 [CompleteSpace E] (hd : d = 2 ∨ d = 3)
    {u : D.Bulk E} {g : D.Derivs E} (hu : D.H10 u) (hg : D.HasGrad u g) :
    lpNorm u 4 D.bulk ≤ D.sobolevFourConst * ‖g‖ := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> norm_num⟩
  have ha : 0 ≤ 1 - (d : ℝ) / 4 := by rcases hd with rfl | rfl <;> norm_num
  have h := Real.rpow_le_rpow (norm_nonneg _) (D.poincare_H10 hu hg) ha
  refine (D.interpolation_H10 hd hu hg).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (interpolationConst_nonneg _))
    (Real.rpow_nonneg (norm_nonneg _) ((d : ℝ) / 4))).trans_eq ?_)
  rw [Real.mul_rpow Metric.diam_nonneg (norm_nonneg _), ← mul_assoc, mul_assoc,
    ← Real.rpow_add_of_nonneg (norm_nonneg _) ha (by positivity),
    sub_add_cancel, Real.rpow_one]
  rfl

theorem sobolev_four_V (hd : d = 2 ∨ d = 3) (v : D.VSpace) :
    lpNorm (v : D.Velocity) 4 D.bulk ≤ D.sobolevFourConst * ‖D.VGradient v‖ :=
  D.sobolev_four_H10 hd (show (v : D.Velocity) ∈ D.V from v.property).2
    (D.hasGrad_VGradient v)

end NavierStokes.Domain
