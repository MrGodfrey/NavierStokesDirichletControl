module

public import NavierStokes.Control.RampLoad
public import NavierStokes.Control.MixedWall
public import NavierStokes.Energy.DriftSolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Removing a normal boundary trace

The initial field need only have an H¹ normal trace, without zero
boundary values. We interpolate down to zero and keep the correction
homogeneous. The coefficient stays zero on the remaining interval.
-/

@[expose] public section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
    (y : D.gradientGraph (Point d)) {h T : ℝ}

def lowerGraph (h t : ℝ) : D.gradientGraph (Point d) :=
  (1 - min (t/h) 1) • y

theorem lowerGraph_continuous (h : ℝ) : Continuous (D.lowerGraph y h) := by
  unfold lowerGraph
  fun_prop

theorem lowerGraph_fst (h t : ℝ) : (D.lowerGraph y h t).val.fst = liftPath y.val.fst 0 h t := by
  rw [liftPath, smul_zero, add_zero]
  rfl

def lowerDrift (h t : ℝ) : D.Drift := D.liftDrift hd (D.lowerGraph y h t)

def lowerSpeed (h : ℝ) : D.Path := (Ioo 0 h).indicator (fun _ => h⁻¹ • (0 - y.val.fst))

def lowerLoad (h t : ℝ) : D.VDual :=
  D.stationaryLoad hd (D.lowerGraph y h t) - D.load (D.lowerSpeed y h t)

theorem lowerDrift_continuous (h : ℝ) : Continuous (D.lowerDrift hd y h) :=
  (D.continuous_liftDrift hd).comp (D.lowerGraph_continuous y h)

theorem lowerLoad_memLp (h T : ℝ) :
    MemLp (D.lowerLoad hd y h) 2 (volume.restrict (Icc 0 T)) := by
  have he : (fun t => D.load (D.lowerSpeed y h t)) =
      (Ioo 0 h).indicator (fun _ => D.load (h⁻¹ • (0 - y.val.fst))) := by
    funext t
    by_cases ht : t ∈ Ioo 0 h
    · rw [lowerSpeed, indicator_of_mem ht, indicator_of_mem ht]
    · rw [lowerSpeed, indicator_of_notMem ht, indicator_of_notMem ht]
      apply ContinuousLinearMap.ext
      intro v
      rw [load_apply,inner_zero_left,zero_apply]
  have hm := Energy.subtract_indicator_memLp (V := D.VGraph)
    (q := D.stationaryLoad hd ∘ D.lowerGraph y h)
    ((D.continuous_stationaryLoad hd).comp (D.lowerGraph_continuous y h)) 0 T h
      (D.load (h⁻¹ • (0 - y.val.fst)))
  rw [← he] at hm
  exact hm

theorem lower_hasDerivAt (hh : 0 < h) {t : ℝ} (ht : 0 < t) (hne : t ≠ h) :
    HasDerivAt (liftPath y.val.fst 0 h) (D.lowerSpeed y h t) t := by
  rcases lt_or_gt_of_ne hne with hr | hr
  · rw [lowerSpeed, indicator_of_mem (show t ∈ Ioo 0 h from ⟨ht,hr⟩)]
    have h' := ((hasDerivAt_id' t).smul_const (h⁻¹ • (0 - y.val.fst))).const_add y.val.fst
    rw [one_smul] at h'
    apply h'.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hr] with s hs
    exact liftPath_ramp _ _ hh (le_of_lt hs)
  · rw [lowerSpeed, indicator_of_notMem (show t ∉ Ioo 0 h from fun h' => hr.not_ge h'.2.le)]
    apply (hasDerivAt_const t (0 : D.Velocity)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with s hs
    exact liftPath_hold _ _ hh (le_of_lt hs)

def lowerProductRate (h : ℝ) (φ : ℝ → D.VGraph) (t : ℝ) : ℝ :=
  ⟪D.VEmbed (φ t), D.lowerSpeed y h t⟫ + ⟪D.VEmbed (deriv φ t), liftPath y.val.fst 0 h t⟫

variable {φ : ℝ → D.VGraph}

theorem lowerProductRate_interval (h : ℝ) (hφ : ContDiff ℝ ∞ φ) (a b : ℝ) :
    IntervalIntegrable (D.lowerProductRate y h φ) volume a b := by
  let g := fun t => ⟪D.VEmbed (φ t), h⁻¹ • (0 - y.val.fst)⟫
  have hg : Continuous g := (D.VEmbed.continuous.comp hφ.continuous).inner continuous_const
  have he : (fun t => ⟪D.VEmbed (φ t), D.lowerSpeed y h t⟫) = (Ioo 0 h).indicator g := by
    funext t
    by_cases ht : t ∈ Ioo 0 h
    · rw [lowerSpeed,indicator_of_mem ht,indicator_of_mem ht]
    · rw [lowerSpeed,indicator_of_notMem ht,indicator_of_notMem ht,inner_zero_right]
  have hs : IntervalIntegrable (fun t => ⟪D.VEmbed (φ t), D.lowerSpeed y h t⟫) volume a b := by
    rw [he,intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (hg.intervalIntegrable a b)).indicator measurableSet_Ioo
  exact hs.add (((D.VEmbed.continuous.comp (hφ.continuous_deriv (by simp))).inner
    (continuous_liftPath y.val.fst 0 h)).intervalIntegrable a b)

theorem lowerProductRate_zero (hh : 0 < h) (hT : h ≤ T) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo 0 T) :
    (∫ t, D.lowerProductRate y h φ t ∂timeMeasure 0 T) = 0 := by
  let g := fun r => ⟪D.VEmbed (φ r), liftPath y.val.fst 0 h r⟫
  have hg : Continuous g :=
    (D.VEmbed.continuous.comp hφ.continuous).inner (continuous_liftPath _ _ _)
  have hdg (t : ℝ) (ht : 0 < t) (hne : t ≠ h) :
      HasDerivAt g (D.lowerProductRate y h φ t) t :=
    HasDerivAt.inner ℝ (D.VEmbed.hasFDerivAt.comp_hasDerivAt t
      (hφ.differentiable (by simp) t).hasDerivAt) (D.lower_hasDerivAt y hh ht hne)
  have i₁ := D.lowerProductRate_interval y h hφ 0 h
  have i₂ := D.lowerProductRate_interval y h hφ h T
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hg.continuousOn
    (fun t ht => hdg t ht.1 ht.2.ne) i₁
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hg.continuousOn
    (fun t ht => hdg t (hh.trans ht.1) ht.1.ne') i₂
  have h₀ : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hs ht).1.false)
  have hT' : φ T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (hs ht).2.false)
  rw [timeMeasure, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hh.le.trans hT),
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, h₁, h₂]
  simp [g,h₀,hT']

end NavierStokes.Domain
