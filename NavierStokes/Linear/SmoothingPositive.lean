module

public import NavierStokes.Linear.Mass
public import NavierStokes.Linear.SmoothingMap
public import NavierStokes.Strong.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Energy and maximal regularity away from the initial time -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes


variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}

variable {c e l M : ℝ} {x : V} {f g d : ℝ → H} {w : ℝ → V}
    {B : ℝ → V →L[ℝ] H}

variable {δ : ℝ}

def regularCost (M δ : ℝ) := Real.sqrt ((δ⁻¹ + M^2) * Real.exp (M^2))

omit [CompleteSpace V] in
theorem Solution.mass_integral (h : Solution i B a b x 0 w d)
    (hab : a ≤ b) (hl : b-a ≤ 1) (hx : ‖i x‖ = 1)
    (hB : BoundedDrift B a b M) :
    (∫ r in a..b, ‖w r‖^2) ≤ Real.exp (M^2) := by
  have he := h.mass_energy hab hB.bound
  rw [hx,one_pow,mul_one] at he
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (he.trans
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (sq_nonneg _) hl)))

omit [CompleteSpace V] in
theorem Solution.start_bound (h : Solution i B a b x 0 w d)
    (hd : 0 < δ) (hb : a+δ ≤ b) (hl : b-a ≤ 1) (hx : ‖i x‖ = 1)
    (hB : BoundedDrift B a b M) :
    ∃ c ∈ Icc a (a+δ), ‖w c‖^2 ≤ δ⁻¹ * Real.exp (M^2) := by
  have ha := le_add_of_nonneg_right hd.le (a := a)
  have hc := (h.strong.continuous.mono (Icc_subset_Icc le_rfl hb)).norm.pow 2
  obtain ⟨c,hc',hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha) hc
  have hi := intervalIntegral.integral_mono_on ha
    (intervalIntegrable_const (μ := volume) (c := ‖w c‖^2))
    (hc.intervalIntegrable_of_Icc ha) (fun y hy => hm hy)
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at hi
  have hu := intervalIntegral.integral_mono_interval le_rfl ha hb
    (ae_of_all _ fun _ => sq_nonneg _) ((h.strong.continuous.norm.pow 2).intervalIntegrable_of_Icc (μ := volume)
      (ha.trans hb))
  exact ⟨c,hc',(le_inv_mul_iff₀ hd).mpr
    (hi.trans (hu.trans (h.mass_integral (ha.trans hb) hl hx hB)))⟩

omit [CompleteSpace V] in
theorem Solution.load_bound (h : Solution i B a b x 0 w d)
    (hc : c ∈ Icc a b) (hl : b-a ≤ 1) (hx : ‖i x‖ = 1)
    (hB : BoundedDrift B a b M) (hf : MemLp (rhs B 0 w) 2 (timeMeasure c b)) :
    ‖hf.toLp _‖^2 ≤ M^2 * Real.exp (M^2) := by
  have hm := h.mass_integral (hc.1.trans hc.2) hl hx hB
  have hi := (h.strong.continuous.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) (hc.1.trans hc.2)
  have hk := intervalIntegral.integral_mono_interval hc.1 hc.2 le_rfl
    (ae_of_all _ fun _ => sq_nonneg _) hi
  rw [norm_sq_interval hf hc.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk.trans hm) (sq_nonneg M))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hc.2 (sq_interval hf hc.2)
    (((h.strong.continuous.mono (Icc_subset_Icc hc.1 le_rfl)).norm.pow 2).intervalIntegrable_of_Icc (μ := volume)
      hc.2 |>.const_mul _) ?_
  intro t ht
  rw [rhs,Pi.zero_apply,zero_add,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((B t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hB.bound t (Icc_subset_Icc hc.1 le_rfl ht)) (norm_nonneg _))) _

theorem Solution.regular_part (hc : IsCompactOperator i) (hi : Function.Injective i)
    (h : Solution i B a b x 0 w d)
    (hd : 0 < δ) (hb : a+δ ≤ b) (hl : b-a ≤ 1) (hx : ‖i x‖ = 1)
    (hB : BoundedDrift B a b M) :
    (∀ t ∈ Icc (a+δ) b, ‖w t‖ ≤ regularCost M δ) ∧
    ∃ hp : MemLp d 2 (timeMeasure (a+δ) b), ‖hp.toLp _‖ ≤ regularCost M δ := by
  obtain ⟨s,hs,he⟩ := h.start_bound hd hb hl hx hB
  have hs' := hs.2.trans hb
  have hr := h.restrict hs.1 hs' le_rfl
  have hf : MemLp (rhs B 0 w) 2 (timeMeasure s b) :=
    rhs_mem (hB.continuous.mono (Icc_subset_Icc hs.1 le_rfl)) MemLp.zero hr.strong.continuous
  have hk := h.load_bound ⟨hs.1,hs'⟩ hl hx hB hf
  have hu : ‖w s‖^2 + ‖hf.toLp _‖^2 ≤ (δ⁻¹ + M^2) * Real.exp (M^2) := by
    rw [add_mul]
    exact add_le_add he hk
  refine ⟨fun t ht => ?_,hr.strong.rate.mono_measure (timeMeasure_mono hs.2 le_rfl),?_⟩
  · exact Real.le_sqrt_of_sq_le
      ((hr.strong.form_bound hc hi hf (Icc_subset_Icc hs.2 le_rfl ht)).trans hu)
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ ((hr.strong.derivative_bound hc hi hf hs').trans hu))
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Lp.norm_toLp,Lp.norm_toLp]
    exact ENNReal.toReal_mono hr.strong.rate.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (timeMeasure_mono hs.2 le_rfl))

omit [CompleteSpace V] [CompleteSpace H] in
theorem Solution.holder_of_rate {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {B : ℝ → V →L[ℝ] H} {f d : ℝ → H}
    (h : Solution i B a b x f w d)
    (hp : MemLp d 2 (timeMeasure c b)) (ha : a ≤ c)
    {s t : ℝ} (hs : s ∈ Icc c b) (ht : t ∈ Icc c b) :
    ‖i (w t) - i (w s)‖ ≤ Real.sqrt |t-s| * ‖hp.toLp _‖ := by
  have aux (y z : ℝ) (hy : c ≤ y) (hyz : y ≤ z) (hz : z ≤ b) :
      ‖i (w z) - i (w y)‖ ≤ Real.sqrt (z-y) * ‖hp.toLp _‖ := by
    have he := (h.restrict (ha.trans hy) hyz hz).strong.primitive z (right_mem_Icc.mpr hyz)
    have hm := hp.mono_measure (timeMeasure_mono hy hz)
    rw [he,add_sub_cancel_left,integral_Ioc_eq_integral_Ioo]
    refine ((norm_integral_le_integral_norm _).trans (Smoothing.L1_bound hm)).trans ?_
    have hv : (timeMeasure y z).real univ = z-y := by
      simp only [timeMeasure,measureReal_def,Measure.restrict_apply_univ]
      exact Real.volume_real_Ioo.trans (max_eq_left (sub_nonneg.mpr hyz))
    rw [hv,Lp.norm_toLp,Lp.norm_toLp]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hp.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (timeMeasure_mono hy hz))) (Real.sqrt_nonneg _)
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact aux s t hs.1 hst ht.2
  · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hts)]
    exact aux t s ht.1 hts hs.2

end NavierStokes.Linear
