module

public import NavierStokes.Linear.SmoothingCost
public import NavierStokes.Linear.SmoothingSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth controls with simultaneous uniform derivative, form and endpoint bounds -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

variable {n : ℕ} [NeZero n] {D : Domain n} {a b c s h σ : ℝ}
    {G : Background n} {S K : Set (Point n)} {f : ℝ → D.Velocity}

open Pressure Metric
open scoped ContDiff

def Smoothing.coeff (D : Domain n) (j : ℕ) : ℝ := (Smoothing.field_bounds D j).choose

theorem Smoothing.coeff_nonneg (D : Domain n) (j : ℕ) : 0 ≤ coeff D j :=
  (field_bounds D j).choose_spec.1

structure SmoothControl (D : Domain n) (G : Background n) (K : Set (Point n))
    (a h : ℝ) (x : D.VGraph) (σ R : ℝ) (F : NavierStokes.Force n)
    (w : ℝ → D.VGraph) (d : ℝ → D.Velocity) : Prop where
  smooth : ContDiff ℝ ∞ F
  support : tsupport F ⊆ Icc (a+h/4) (a+3*h/5) ×ˢ K
  derivatives : ∀ j z, ‖iteratedFDeriv ℝ j F z‖ ≤ Smoothing.coeff D j * σ⁻¹ ^ (2*(n+1+j)) * R
  load : ‖body D smooth.continuous a (a+h)‖ ≤ R
  solve : Solution (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h)
    x (bodySlice D smooth.continuous) w d
  form : ∀ t ∈ Icc a (a+h), ‖w t‖ ≤ R
  last : ∀ t ∈ Icc (a+3*h/4) (a+h), ‖D.massInclusion (w t)‖ ≤ R * σ

open Smoothing
variable {x : D.VGraph} {A B R : ℝ}

set_option maxHeartbeats 700000


theorem Supported.control (hs : Supported D G S a (a+h) (a+h/3) (h/6) x f)
    (hh : h ∈ Ioc 0 1) (hσ : 0 < σ) (hr : σ ≤ h/12)
    (ha : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.forward D) a (a+h) A)
    (hb : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.backward D) a (a+h) B)
    (hx : ‖x‖ ≤ R) (hf : ‖hs.mem.toLp _‖ ≤ R)
    (hc : IsClosed K) (hk : ∀ y ∈ S, closedBall y (σ^2) ⊆ K) :
    ∃ F w d, SmoothControl D G K a h x σ (Real.exp (factor A B * (h^4)⁻¹) * R) F w d := by
  have ho : a ≤ a+h := by linarith [hh.1]
  have hl : a+h-a ≤ 1 := by linarith [hh.2]
  have hu : σ^2 ≤ σ := pow_le_of_le_one hσ.le (by linarith [hh.2]) (by decide)
  have hp := pow_pos hσ 2
  obtain ⟨w,d,hw,hend⟩ := hs.smooth hh hp (hu.trans hr) hb
  obtain ⟨he,hA,hB⟩ := cost_bound (a := a) (K := A) (M := B) hh
  have hR := (norm_nonneg _).trans hx
  have hM := mul_le_mul_of_nonneg_right he hR
  rw [one_mul] at hM
  have hm := (field_norm hp hs.mem).trans hf
  refine ⟨field (σ^2) hs.mem,w,d,field_smooth _ _,field_support hs hp (hu.trans hr) hc hk,
    ?_,hm.trans hM,hw,?_,?_⟩
  · intro j z
    have hj := (field_bounds D j).choose_spec.2 ho hl hs.mem hp z
    rw [← inv_pow,← pow_mul] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left (hf.trans hM)
      (mul_nonneg (coeff_nonneg D j) (by positivity)))
  · intro t ht
    have hq := (bodySlice_memLp D (field_smooth (σ^2) hs.mem).continuous a (a+h)).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    exact (hw.form_bound D.massInclusion_compact D.massInclusion_injective ha.continuous hq
      ha.bound ht).trans (mul_le_mul hA (max_le hx hm) (le_max_of_le_left (norm_nonneg _))
        (Real.exp_pos _).le)
  · intro t ht
    have h₁ := hend t ht
    rw [Real.sqrt_sq hσ.le] at h₁
    have hn : 0 ≤ regularCost B (h/12) := Real.sqrt_nonneg _
    calc
      _ ≤ _ := h₁
      _ ≤ (2*σ) * regularCost B (h/12) * ‖hs.mem.toLp _‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hu]) hn) (norm_nonneg _)
      _ = 2 * regularCost B (h/12) * ‖hs.mem.toLp _‖ * σ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hB hf (norm_nonneg _) (Real.exp_pos _).le) hσ.le

theorem UniformSupport.smooth {p q : ℝ}
    (hw : UniformSupport D G S p q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a h, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 → ∀ x : D.VGraph,
      ∀ σ : ℝ, 0 < σ → σ ≤ h/12 → ∀ K : Set (Point n), IsClosed K →
      (∀ y ∈ S, closedBall y (σ^2) ⊆ K) →
      ∃ F w d, SmoothControl D G K a h x σ (Real.exp (C*(h^4)⁻¹) * ‖x‖) F w d := by
  obtain ⟨C,hC,hs⟩ := hw
  obtain ⟨A,_,hA⟩ := exists_drift_bound p q (G.forward_smooth D).continuous
  obtain ⟨B,_,hB⟩ := exists_drift_bound p q (G.backward_smooth D).continuous
  refine ⟨factor A B + C,by linarith [factor_one A B],fun a h ha hb hh x σ hσ hr K hc hk => ?_⟩
  obtain ⟨f,hu,hf⟩ := hs a h ha hb hh x
  have he : 1 ≤ Real.exp (C * (h^4)⁻¹) := Real.one_le_exp_iff.mpr
    (mul_nonneg (zero_le_one.trans hC) (inv_nonneg.mpr (by positivity)))
  have hm := Icc_subset_Icc ha hb
  rw [add_mul,Real.exp_add,mul_assoc]
  refine hu.control hh hσ hr ⟨hA.continuous.mono hm,fun _ ht => hA.bound _ (hm ht)⟩
    ⟨hB.continuous.mono hm,fun _ ht => hB.bound _ (hm ht)⟩ ?_ ?_ hc hk
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg x)
  · exact hf.trans (mul_le_mul_of_nonneg_left (D.VEmbed_norm_le x) (Real.exp_pos _).le)

theorem Observes.smooth {p q κ L : ℝ}
    (hw : Observes D G S p q κ L R)
    (hS : MeasurableSet S) (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hR : 0 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a h, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 → ∀ x : D.VGraph,
      ∀ σ : ℝ, 0 < σ → σ ≤ h/12 → ∀ K : Set (Point n), IsClosed K →
      (∀ y ∈ S, closedBall y (σ^2) ⊆ K) →
      ∃ F w d, SmoothControl D G K a h x σ (Real.exp (C*(h^4)⁻¹) * ‖x‖) F w d :=
  (hw.uniformSupport hS hκ hL hR).smooth

end NavierStokes.Linear
