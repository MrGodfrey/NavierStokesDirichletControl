module

public import NavierStokes.Linear.SmoothingSpace
public import NavierStokes.Linear.SmoothingPositive
import Mathlib.Tactic.Linarith

/-! # Temporal averaging away from slab endpoints -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

variable {n : ℕ} [NeZero n] {D : Domain n} {a b c s h σ : ℝ}
    {G : Background n} {S K : Set (Point n)} {f : ℝ → D.Velocity}


theorem local_mass {t : ℝ} (hσ : 0 < σ) (hl : a+σ < t) (hr : t+σ < s) :
    (∫ y, k σ (t-y) ∂timeMeasure a s) = 1 := by
  rw [timeMeasure, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_left_eq_self,
    mass _ hσ]
  intro y hy
  by_contra hn
  have hb := radius hσ hn
  rw [Real.norm_eq_abs,abs_le] at hb
  exact hy ⟨by linarith,by linarith⟩

theorem avg_gap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t A : ℝ} (hσ : 0 < σ) (hl : a+σ < t) (hr : t+σ < s)
    (v : Lp E 2 (timeMeasure a s)) (z : E)
    (h : ∀ᵐ y ∂timeMeasure a s, |t-y| ≤ σ → ‖v y-z‖ ≤ A) :
    ‖avg σ v t-z‖ ≤ A := by
  obtain ⟨C,hC⟩ := bounded ℝ hσ
  have hw : Continuous (fun y => k σ (t-y)) := (smooth σ).continuous.comp
    (continuous_const.sub continuous_id)
  have hi : Integrable (fun y => k σ (t-y)) (timeMeasure a s) :=
    Integrable.mono' (integrable_const C) hw.aestronglyMeasurable (ae_of_all _ fun _ => hC _)
  have he : avg σ v t-z = ∫ y, k σ (t-y) • (v y-z) ∂timeMeasure a s := by
    simp_rw [smul_sub]
    rw [integral_sub (weighted hσ v t) (hi.smul_const z), integral_smul_const,
      local_mass hσ hl hr, one_smul]
    rfl
  rw [he]
  refine (norm_integral_le_of_norm_le (hi.mul_const A) ?_).trans_eq ?_
  · filter_upwards [h] with y hy
    rw [norm_smul, Real.norm_of_nonneg (nonneg hσ _)]
    by_cases hn : k σ (t-y) = 0
    · rw [hn,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hy (by simpa [Real.norm_eq_abs] using radius hσ hn))
      (nonneg hσ _)
  · rw [integral_mul_const,local_mass hσ hl hr,one_mul]

variable {x : D.VGraph}

omit [NeZero n] in
theorem avg_restrict (hs : Supported D G S a (a+h) (a+h/3) (h/6) x f)
    (ht : s ∈ Icc (a+3*h/4) (a+h)) (σ t : ℝ) :
    avg σ (hs.mem.toLp f) t =
      avg σ ((hs.mem.mono_measure (timeMeasure_mono le_rfl ht.2)).toLp f) t := by
  let g := fun z => k σ (t-z) • f z
  have hm : timeMeasure a s = (timeMeasure a (a+h)).restrict (Ioo a s) :=
    (Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl ht.2)).symm
  have hr : (∫ z, g z ∂timeMeasure a s) = ∫ z, g z ∂timeMeasure a (a+h) := by
    rw [hm,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := a+h))] with z hz
    by_cases hzs : z ∈ Ioo a s
    · rw [indicator_of_mem hzs]
    rw [indicator_of_notMem hzs]
    have hu : z ∉ Ioo (a+h/3) (a+h/3+h/6) := fun hh =>
      hzs ⟨hz.1,by linarith [ht.1,ht.2,hh.2]⟩
    simp [g,hs.time z hu]
  refine Eq.trans ?_ (hr.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hs.mem.coeFn_toLp] with z hz
    rw [hz]
  · apply integral_congr_ae
    filter_upwards [(hs.mem.mono_measure (timeMeasure_mono le_rfl ht.2)).coeFn_toLp] with z hz
    rw [hz]

end Smoothing
end NavierStokes.Linear
