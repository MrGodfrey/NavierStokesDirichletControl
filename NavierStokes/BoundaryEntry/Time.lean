module

public import NavierStokes.BoundaryLocal.TimeBound
public import NavierStokes.Linear.SmoothingPositive
public import NavierStokes.Equations.JoinPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # L² estimates on shrinking transition intervals -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Linear.Boundary.TimeBound

open Stokes

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {a b s t r M R S : ℝ} {f g : ℝ → X}

theorem nonneg (h : TimeBound a b f R) : 0 ≤ R := (norm_nonneg _).trans h.choose_spec

theorem congr (h : TimeBound a b f R) (e : f =ᵐ[timeMeasure a b] g) :
    TimeBound a b g R :=
  h.dominated (h.mem.aestronglyMeasurable.congr e) (e.mono fun _ h' => h' ▸ le_rfl)

theorem sub (h : TimeBound a b f R) (h' : TimeBound a b g S) :
    TimeBound a b (f-g) (R+S) := by
  obtain ⟨hf,hr⟩ := h
  obtain ⟨hg,hs⟩ := h'
  refine ⟨hf.sub hg,?_⟩
  rw [hf.toLp_sub hg]
  exact (norm_sub_le _ _).trans (add_le_add hr hs)

theorem restrict (h : TimeBound a b f R) (hs : a ≤ s) (ht : t ≤ b) :
    TimeBound s t f R := by
  obtain ⟨hf,hR⟩ := h
  have hm := timeMeasure_mono hs ht
  refine ⟨hf.mono_measure hm,le_trans ?_ hR⟩
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ hm)

theorem small (hab : a ≤ b) (h : MemLp f 2 (timeMeasure a b)) (hr : 0 < r) :
    ∀ᶠ s in 𝓝 a, s ∈ Icc a b → TimeBound a s f r := by
  have hc := (Energy.Galerkin.primitive_ac (sq_interval h hab)).continuousOn
    a left_mem_uIcc
  have ht := hc.eventually (gt_mem_nhds (show (∫ u in a..a, ‖f u‖^2) < r^2 by
    rw [intervalIntegral.integral_same];positivity))
  rw [uIcc_of_le hab, eventually_nhdsWithin_iff] at ht
  filter_upwards [ht] with s hs hs'
  have hm := h.mono_measure (timeMeasure_mono le_rfl hs'.2)
  refine ⟨hm,(lt_of_pow_lt_pow_left₀ 2 hr.le ?_).le⟩
  rw [norm_sq_interval hm hs'.1]
  exact hs hs'

theorem extend_zero (hs : a ≤ s) (hb : s ≤ b) (h : TimeBound a s f R)
    (hz : ∀ t ∈ Ioo s b, f t = 0) : TimeBound a b f R := by
  obtain ⟨hf,hR⟩ := h
  have he : f =ᵐ[timeMeasure s b] 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hz)
  have hm : MemLp f 2 (timeMeasure a b) := by
    rw [timeMeasure_join hs hb]
    exact hf.add_measure (MemLp.zero.ae_eq he.symm)
  have ht : (∫ t in s..b, ‖f t‖^2) = 0 := by
    rw [intervalIntegral.integral_of_le hb,integral_Ioc_eq_integral_Ioo]
    exact integral_eq_zero_of_ae (he.mono fun _ h' => by simp [h'])
  refine ⟨hm,le_trans (le_of_eq ?_) hR⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_interval hm (hs.trans hb),norm_sq_interval hf hs,
    ← intervalIntegral.integral_add_adjacent_intervals (sq_interval hf hs)
      (sq_interval (hm.mono_measure (timeMeasure_mono hs le_rfl)) hb),ht,add_zero]

theorem pointwise (hab : a ≤ b) (hR : 0 ≤ R)
    (hm : AEStronglyMeasurable f (timeMeasure a b))
    (hf : ∀ᵐ t ∂timeMeasure a b, ‖f t‖ ≤ R) :
    TimeBound a b f (Real.sqrt (b-a) * R) := by
  have hh : MemLp f 2 (timeMeasure a b) := MemLp.of_bound hm R hf
  refine ⟨hh,le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
  rw [norm_sq_interval hh hab,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hab)]
  have hle := intervalIntegral.integral_mono_ae_restrict hab (sq_interval hh hab)
    (intervalIntegrable_const (c := R^2)) (by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact hf.mono fun _ ht => pow_le_pow_left₀ (norm_nonneg _) ht _)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hle

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]

theorem bilinear (L : X →L[ℝ] Y →L[ℝ] Z) {y : ℝ → Y}
    (h : TimeBound a b f R) (hy : AEStronglyMeasurable y (timeMeasure a b))
    (hM : 0 ≤ M) (hb : ∀ᵐ t ∂timeMeasure a b, ‖y t‖ ≤ M) :
    TimeBound a b (fun t => L (f t) (y t)) (‖L‖*R*M) := by
  have hL := h.map L
  have hc : TimeBound a b (M • (L ∘ f)) (‖L‖*R*M) := by
    obtain ⟨h₁,h₂⟩ := hL
    refine ⟨h₁.const_smul M,?_⟩
    rw [h₁.toLp_const_smul,norm_smul,Real.norm_of_nonneg hM,mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ hM
  refine hc.dominated (((L.continuous.comp (continuous_fst (X := X) (Y := Y))).clm_apply
    continuous_snd).comp_aestronglyMeasurable (f := fun t => (f t,y t))
      (h.mem.aestronglyMeasurable.prodMk hy)) ?_
  filter_upwards [hb] with t ht
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hM,mul_comm]
  exact ((L (f t)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

end NavierStokes.Linear.Boundary.TimeBound
