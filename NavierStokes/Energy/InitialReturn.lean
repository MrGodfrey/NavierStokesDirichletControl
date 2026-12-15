module

public import NavierStokes.Energy.ReturnCoercive
public import NavierStokes.Equations.InteriorDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Recovering a V initial state at arbitrarily early times

The weak equation is needed here only against one fixed vector, the
initial velocity. If every early time failed the H¹ bound, the previous
strict pointwise gap would contradict the energy inequality integrated
over any short enough interval.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {hd : d = 2 ∨ d = 3}
  {v : ℝ → D.VGraph} {u : D.Path} {y : D.VGraph} {T L ε : ℝ}

/-- The weak equation integrated from the initial time, with one test. -/
def TestsInitial (hd : d = 2 ∨ d = 3) (u : D.Path) (v : ℝ → D.VGraph)
    (y : D.VGraph) (T : ℝ) : Prop :=
  Integrable (fun t => D.testedRate hd y (v t)) (timeMeasure 0 T) ∧
    ∀ t ∈ Icc 0 T, ⟪u t,D.VEmbed y⟫ +
        (∫ r in Ioo 0 t, D.testedRate hd y (v r)) = ‖D.VEmbed y‖^2

theorem TestsInitial.integral_nonpos (h : D.TestsInitial hd u v y T)
    (hu : D.LerayHopf (D.VEmbed y) 0 u 0 T)
    (he : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (v t) = u t) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IntegrableOn (fun t => ‖(v t).val.snd‖^2 - D.testedRate hd y (v t)) (Ioo 0 s) ∧
      (∫ t in Ioo 0 s, ‖(v t).val.snd‖^2 - D.testedRate hd y (v t)) ≤ 0 := by
  obtain ⟨g,hg,hg0,_⟩ := hu.energy
  have ha : (fun t => ‖(v t).val.snd‖^2) =ᵐ[timeMeasure 0 s] fun t => ‖g t‖^2 := by
    apply ae_mono (timeMeasure_mono le_rfl hs.2)
    filter_upwards [he,hg.2.2] with t ht ht'
    have hgrad := D.VEmbed_hasGrad (v t)
    rw [ht] at hgrad
    rw [hgrad.unique ht']
  have hv : Integrable (fun t => ‖(v t).val.snd‖^2) (timeMeasure 0 s) :=
    (hg.2.1.norm.integrable_sq.mono_measure (timeMeasure_mono le_rfl hs.2)).congr ha.symm
  have hr := h.1.mono_measure (timeMeasure_mono le_rfl hs.2)
  refine ⟨hv.sub hr,?_⟩
  have hE := hg0 s hs
  simp only [D.power_zero,Pi.zero_apply,integral_zero,mul_zero,add_zero,hu.initial,integral_Ioc_eq_integral_Ioo] at hE
  have hd₂ := sq_nonneg (dist (u s) (D.VEmbed y))
  rw [Energy.real_polar] at hd₂
  change (∫ t, ‖(v t).val.snd‖^2 - D.testedRate hd y (v t) ∂timeMeasure 0 s) ≤ 0
  rw [integral_sub hv hr,integral_congr_ae ha]
  unfold timeMeasure
  linarith only [hE, hd₂, h.2 s hs]

private theorem small_value_ae {A : ℝ → ℝ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (ha : IntegrableOn A (Ioo 0 s)) (he : (∫ t in Ioo 0 s, A t) ≤ 0)
    {P : ℝ → Prop} (hp : ∀ᵐ t ∂timeMeasure 0 s, P t) :
    ∃ t ∈ Ioo 0 s, P t ∧ A t < c := by
  by_contra hn
  have hl : (fun _ => c) ≤ᵐ[timeMeasure 0 s] A := by
    filter_upwards [hp,ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact le_of_not_gt fun h => hn ⟨t,ht',ht,h⟩
  have hi : IntegrableOn (fun _ => c) (Ioo 0 s) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have h := (setIntegral_mono_ae_restrict hi ha hl).trans he
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le hs.le,sub_zero] at h
  exact (mul_pos hs hc).not_ge h

theorem TestsInitial.early_return (h : D.TestsInitial hd u v y T)
    (hu : D.LerayHopf (D.VEmbed y) 0 u 0 T)
    (he : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (v t) = u t)
    (hT : 0 < T) (hL : 0 < L) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 L, t < T ∧ D.SmallH1 (u t - D.VEmbed y) ε := by
  obtain ⟨δ,hδ,hgap⟩ := D.return_coercive hd y hε
  obtain ⟨r,hr,hnear⟩ := Metric.continuousWithinAt_iff.mp hu.strong_initial δ hδ
  let s := min T (min L r)
  have hs : 0 < s := lt_min hT (lt_min hL hr)
  have hsT : s ≤ T := min_le_left _ _
  obtain ⟨ha,hb⟩ := h.integral_nonpos hu he (s := s) ⟨hs.le,hsT⟩
  obtain ⟨t,ht,het,hsmall⟩ := small_value_ae hs (show 0 < ε^2 / 4 by positivity) ha hb
    (ae_mono (timeMeasure_mono le_rfl hsT) he)
  obtain ⟨htT,ht'⟩ := lt_min_iff.mp ht.2
  obtain ⟨htL,htr⟩ := lt_min_iff.mp ht'
  have hdist := hnear ⟨ht.1.le, htT.le⟩
    (by rwa [Real.dist_eq,sub_zero,abs_of_pos ht.1])
  rw [hu.initial,← het,dist_eq_norm,← map_sub] at hdist
  have hv : ‖v t-y‖ < ε := lt_of_not_ge fun hn => hsmall.not_ge (hgap _ hn hdist)
  refine ⟨t,⟨ht.1,htL⟩,htT,?_⟩
  rw [← het,← map_sub,D.smallH1_iff_VNorm (D.VEmbed_mem _),D.VNorm_embed]
  exact hv

end NavierStokes.Domain
