module

public import NavierStokes.Linear.SmoothingTime
import Mathlib.Tactic.Linarith

/-! # Transfer of the two averages onto the test path -/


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

attribute [local instance] compactCarrier

open Pressure
set_option maxHeartbeats 550000

variable {x : D.VGraph} {U V : ℝ → D.Velocity}

theorem transfer (hs : Supported D G S a (a+h) (a+h/3) (h/6) x f)
    (ht : s ∈ Icc (a+3*h/4) (a+h)) (hσ : 0 < σ)
    (he : ∀ z, V z = average (bulk_mem D) σ (U z)) (hv : MemLp V 2 (timeMeasure a s)) :
    (∫ t, ⟪bodySlice D (field_smooth σ hs.mem).continuous t,U t⟫ ∂timeMeasure a s) =
    ∫ t, ⟪f t,avg σ (hv.toLp V) t⟫ ∂timeMeasure a s := by
  have hf := hs.mem.mono_measure (timeMeasure_mono le_rfl ht.2)
  refine Eq.trans ?_ ((swap hσ (hf.toLp _) (hv.toLp _)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with t hv'
    rw [slice_eq,avg_restrict hs ht,average_adjoint (bulk_mem D) hσ,hv',he]
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t hf'
    rw [hf']

theorem int_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℝ → E} (hu : MemLp u 2 (timeMeasure a s)) (hv : MemLp v 2 (timeMeasure a s)) :
    Integrable (fun t => ⟪u t,v t⟫) (timeMeasure a s) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp _) (hv.toLp _)).congr ?_
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with t hx hy
  rw [hx,hy]

theorem transfer_bound (hs : Supported D G S a (a+h) (a+h/3) (h/6) x f)
    (hh : h ∈ Ioc 0 1) (ht : s ∈ Icc (a+3*h/4) (a+h)) (hσ : 0 < σ) (hr : σ ≤ h/12)
    (he : ∀ z, V z = average (bulk_mem D) σ (U z)) (hv : MemLp V 2 (timeMeasure a s))
    (hu : MemLp U 2 (timeMeasure a s)) {A : ℝ} (hA : 0 ≤ A)
    (he' : ∀ t ∈ Ioo (a+h/3) (a+h/3+h/6), ∀ y, |t-y| ≤ σ → ‖V y-U t‖ ≤ A) :
    |(∫ t, ⟪bodySlice D (field_smooth σ hs.mem).continuous t,U t⟫ ∂timeMeasure a s) -
      (∫ t, ⟪f t,U t⟫ ∂timeMeasure a s)| ≤ A * ‖hs.mem.toLp _‖ := by
  have hf := hs.mem.mono_measure (timeMeasure_mono le_rfl ht.2)
  have hgap (t : ℝ) (ht' : t ∈ Ioo (a+h/3) (a+h/3+h/6)) :
      ‖avg σ (hv.toLp _) t-U t‖ ≤ A := by
    refine avg_gap hσ (by linarith [ht'.1]) (by linarith [ht'.2,ht.1]) _ _ ?_
    filter_upwards [hv.coeFn_toLp] with y hy
    rw [hy]
    exact he' t ht' y
  rw [transfer hs ht hσ he hv,← integral_sub (int_pair hf (avg_mem (hv.toLp _) (time_mem a s) σ))
    (int_pair hf hu), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hf.integrable (by norm_num)).norm.const_mul A) ?_).trans ?_
  · filter_upwards with t
    rw [← inner_sub_right,Real.norm_eq_abs,mul_comm]
    by_cases hm : t ∈ Ioo (a+h/3) (a+h/3+h/6)
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgap t hm) (norm_nonneg _))
    simp [hs.time t hm]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((L1_bound hf).trans ?_) hA
  refine (mul_le_of_le_one_left (norm_nonneg _) (time_size (by linarith [ht.1,hh.1])
    (by linarith [ht.2,hh.2]))).trans ?_
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hs.mem.eLpNorm_ne_top (eLpNorm_mono_measure _ (timeMeasure_mono le_rfl ht.2))

end Smoothing
end NavierStokes.Linear
