module

public import NavierStokes.Control.Lift
public import NavierStokes.Energy.PhysicalInitial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix energy and one-sided growth for the ramp and hold

The adjusted work density incorporates exactly the difference between
the gradient dissipation in the graph inequality and the graph norm
required before splitting the stationary load.
-/

@[expose] public section

open Set MeasureTheory

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U : D.Path} {z : ℝ → D.VGraph} {F : ℝ → D.VDual}
  {ν a T h s t α β R p : ℝ} {q : D.VDual}

/-- The work alone bounds growth from each allowed starting time. -/
theorem GraphEnergyFrom.growth_from (he : D.GraphEnergyFrom U z F ν a T) (hν : 0 ≤ ν)
    (t : ℝ) (ht : t ∈ Icc a T) :
    ‖U t‖ ^ 2 ≤ ‖U a‖ ^ 2 + ∫ r in Ioc a t, 2 * F r (z r) := by
  rw [integral_const_mul]
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hν)
    (integral_nonneg fun _ => sq_nonneg _))).trans (he t ht)

theorem GraphEnergyFrom.growth_of_nonneg (he : D.GraphEnergyFrom U z F ν 0 T)
    (hν : 0 ≤ ν) (hlate : ∀ᵐ a ∂timeMeasure 0 T, D.GraphEnergyFrom U z F ν a T)
    (hwork : Integrable (fun t => F t (z t)) (timeMeasure 0 T)) :
    Growth U T :=
  ⟨_, hwork.const_mul 2, he.growth_from hν, hlate.mono fun _ h => h.growth_from hν⟩

theorem GraphEnergyFrom.growth (he : D.GraphEnergyFrom U z F 1 0 T)
    (hlate : ∀ᵐ a ∂timeMeasure 0 T, D.GraphEnergyFrom U z F 1 a T)
    (hwork : Integrable (fun t => F t (z t)) (timeMeasure 0 T)) :
    Growth U T :=
  he.growth_of_nonneg zero_le_one hlate hwork

set_option maxHeartbeats 600000 in
theorem GraphEnergyFrom.growth_L2 (he : D.GraphEnergyFrom U z F 1 0 T)
    (hlate : ∀ᵐ a ∂timeMeasure 0 T, D.GraphEnergyFrom U z F 1 a T)
    (hF : MemLp F 2 (timeMeasure 0 T)) (hz : MemLp z 2 (timeMeasure 0 T)) :
    Growth U T :=
  he.growth hlate (Energy.dual_power_integrable (X := D.VGraph) hF hz)

theorem GraphEnergyFrom.mass_bddAbove (he : D.GraphEnergyFrom U z F 1 0 T)
    (hwork : Integrable (fun t => F t (z t)) (timeMeasure 0 T)) :
    BddAbove ((fun t => ‖U t‖ ^ 2) '' Icc 0 T) := by
  refine ⟨‖U 0‖ ^ 2 + ∫ r in Ioo 0 T, ‖2 * F r (z r)‖, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine (he.growth_from zero_le_one t ht).trans (add_le_add le_rfl ?_)
  rw [integral_Ioc_eq_integral_Ioo]
  refine (le_trans (le_abs_self _) (norm_integral_le_integral_norm (fun r => 2 * F r (z r)))).trans ?_
  exact setIntegral_mono_set (hwork.const_mul 2).norm (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ hx => Ioo_subset_Ioo le_rfl ht.2 hx)

/-- Integrate a ramp bound and a hold bound along any prefix, without
assuming that its right endpoint lies past the switch. -/
theorem ramp_hold_prefix {f g : ℝ → ℝ} {K J : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hf : Integrable f (timeMeasure 0 (h+s)))
    (hg : Integrable g (timeMeasure 0 (h+s)))
    (hr : ∀ᵐ r ∂timeMeasure 0 h, f r ≤ K)
    (hl : ∀ᵐ r ∂timeMeasure h (h+s), f r ≤ J + 2 * g r)
    (ht : t ≤ h+s) :
    (∫ r in Ioc 0 t, f r) ≤ h * K + s * J + 2 * (∫ r in Ioc h t, g r) := by
  have h₁ : (∫ r in Ioc 0 (min h t), f r) ≤ h * K := by
    rw [integral_Ioc_eq_integral_Ioo]
    have hc : IntegrableOn (fun _ : ℝ => K) (Ioo 0 (min h t)) volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    have he := setIntegral_mono_ae_restrict
      (hf.mono_measure (timeMeasure_mono le_rfl ((min_le_right h t).trans ht))) hc
      (ae_mono (timeMeasure_mono le_rfl (min_le_left h t)) hr)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_right (max_le (min_le_left h t) hh) hK)
  have h₂ : (∫ r in Ioc h t, f r) ≤ s * J + 2 * (∫ r in Ioc h t, g r) := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hc : IntegrableOn (fun _ : ℝ => J) (Ioo h t) volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    have hg' := (hg.mono_measure (timeMeasure_mono hh ht)).const_mul 2
    have he := setIntegral_mono_ae_restrict (hf.mono_measure (timeMeasure_mono hh ht))
      (hc.add hg') (ae_mono (timeMeasure_mono le_rfl ht) hl)
    simp only [Pi.add_apply] at he
    rw [integral_add hc hg', integral_const_mul, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo] at he
    exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_right (max_le (by linarith) hs) hJ) _)
  have hsplit : (∫ r in Ioc 0 t, f r) =
      (∫ r in Ioc 0 (min h t), f r) + ∫ r in Ioc h t, f r := by
    rcases le_total t h with hth | hht
    · simp [min_eq_right hth, Ioc_eq_empty_of_le hth]
    · rw [min_eq_left hht, ← Ioc_union_Ioc_eq_Ioc hh hht,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hf.mono_measure (Energy.timeMeasure_Ioc_le le_rfl (hht.trans ht)))
          (hf.mono_measure (Energy.timeMeasure_Ioc_le hh ht))]
  rw [hsplit, add_assoc (h * K)]
  exact add_le_add h₁ h₂

/-- Work after restoring the graph-norm part of the prefix inequality. -/
noncomputable def rampWork (F : ℝ → D.VDual) (z : ℝ → D.VGraph) (r : ℝ) : ℝ :=
  2 * F r (z r) + (3/2) * ‖z r‖ ^ 2 - 2 * ‖(z r).val.snd‖ ^ 2

theorem rampWork_eq (F : ℝ → D.VDual) (z : ℝ → D.VGraph) (r : ℝ) :
    rampWork F z r = 2 * F r (z r) + 2 * ‖D.VEmbed (z r)‖ ^ 2 - ‖z r‖ ^ 2 / 2 := by
  rw [rampWork, D.VGraph_norm_sq]
  ring

theorem rampWork_integrable (hwork : Integrable (fun r => F r (z r)) (timeMeasure 0 T))
    (hz : MemLp z 2 (timeMeasure 0 T)) : Integrable (rampWork F z) (timeMeasure 0 T) :=
  ((hwork.const_mul 2).add (hz.norm.integrable_sq.const_mul (3/2))).sub
    ((hz.continuousLinearMap_comp D.graphDerivative).norm.integrable_sq.const_mul 2)

theorem GraphEnergyFrom.rampWork_le (he : D.GraphEnergyFrom U z F 1 0 T) (h₀ : U 0 = 0)
    (hwork : Integrable (fun r => F r (z r)) (timeMeasure 0 T))
    (hz : MemLp z 2 (timeMeasure 0 T)) (ht : t ∈ Icc 0 T) :
    ‖U t‖ ^ 2 + (3/2) * (∫ r in Ioc 0 t, ‖z r‖ ^ 2) ≤ ∫ r in Ioc 0 t, rampWork F z r := by
  have hm := Energy.timeMeasure_Ioc_le (show (0:ℝ) ≤ 0 from le_rfl) ht.2
  have hi := (hwork.mono_measure hm).const_mul 2
  have hj := ((hz.mono_measure hm).norm.integrable_sq).const_mul (3/2)
  have hk : IntegrableOn (fun r => 2 * ‖(z r).val.snd‖ ^ 2) (Ioc 0 t) :=
    ((hz.mono_measure hm).continuousLinearMap_comp D.graphDerivative).norm.integrable_sq.const_mul 2
  have h := he t ht
  rw [h₀, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, mul_one] at h
  unfold rampWork
  have hij : IntegrableOn (fun r => 2 * F r (z r) + (3/2) * ‖z r‖ ^ 2) (Ioc 0 t) :=
    hi.add hj
  rw [integral_sub hij hk, integral_add hi hj,
    integral_const_mul, integral_const_mul, integral_const_mul]
  linarith only [h]

set_option maxHeartbeats 600000 in
/-- Keep the exact ramp and hold coefficients and the action of the
fixed stationary residual. No continuity of the graph path is required. -/
theorem GraphEnergyFrom.rawEnergy (he : D.GraphEnergyFrom U z F 1 0 (h+s))
    (hh : 0 < h) (hs : 0 ≤ s) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hR : 0 ≤ R)
    (h₀ : U 0 = 0) (hz : MemLp z 2 (timeMeasure 0 (h+s)))
    (hF : MemLp F 2 (timeMeasure 0 (h+s))) (hu : (fun t => D.VEmbed (z t)) =ᵐ[timeMeasure 0 (h+s)] U)
    (hramp : ∀ r ∈ Ioo 0 h, let Z := z r;
      2 * F r Z + 2 * ‖D.VEmbed Z‖ ^ 2 ≤
        ‖Z‖ ^ 2 / 2 + α * ‖D.VEmbed Z‖ ^ 2 + R + 2 * (p / h) * ‖D.VEmbed Z‖)
    (hhold : ∀ r ∈ Ioo h (h+s), let Z := z r;
      2 * F r Z + 2 * ‖D.VEmbed Z‖ ^ 2 ≤ ‖Z‖ ^ 2 / 2 + β * ‖D.VEmbed Z‖ ^ 2 + 2 * |q Z|) :
    RawEnergy q h s (h * α + s * β) (h * R) p z (fun t => ‖U t‖ ^ 2) := by
  have hw := Energy.dual_power_integrable hF hz
  have ht₀ := left_mem_Icc.mpr (add_nonneg hh.le hs)
  let S := (fun t => ‖U t‖ ^ 2) '' Icc 0 (h+s)
  let M := sSup S
  have hM : IsLUB S M := isLUB_csSup ⟨_, mem_image_of_mem _ ht₀⟩ (he.mass_bddAbove hw)
  have hm : 0 ≤ M := (sq_nonneg _).trans (hM.1 (mem_image_of_mem _ ht₀))
  have hbound : ∀ᵐ r ∂timeMeasure 0 (h+s), ‖D.VEmbed (z r)‖ ^ 2 ≤ M := by
    filter_upwards [hu, ae_restrict_mem measurableSet_Ioo] with r hr hmem
    rw [hr]
    exact hM.1 (mem_image_of_mem _ (Ioo_subset_Icc_self hmem))
  let K := α * M + R + 2 * (p / h) * Real.sqrt M
  have hr : ∀ᵐ r ∂timeMeasure 0 h, rampWork F z r ≤ K := by
    filter_upwards [ae_mono (timeMeasure_mono le_rfl (le_add_of_nonneg_right hs)) hbound,
      ae_restrict_mem measurableSet_Ioo] with r hb hmem
    rw [rampWork_eq]
    unfold K
    linarith only [hramp r hmem, mul_le_mul_of_nonneg_left hb hα,
      mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hb)
        (show 0 ≤ 2 * (p / h) by positivity)]
  have hl : ∀ᵐ r ∂timeMeasure h (h+s), rampWork F z r ≤ β * M + 2 * |q (z r)| := by
    filter_upwards [ae_mono (timeMeasure_mono hh.le le_rfl) hbound,
      ae_restrict_mem measurableSet_Ioo] with r hb hmem
    rw [rampWork_eq]
    linarith only [hhold r hmem, mul_le_mul_of_nonneg_left hb hβ]
  have hg : Integrable (fun r => |q (z r)|) (timeMeasure 0 (h+s)) :=
    (q.integrable_comp (hz.integrable (by norm_num))).abs
  refine ⟨M, hM, hu.mono fun _ hr => congrArg (fun x => ‖x‖ ^ 2) hr,
    fun t ht => ⟨sq_nonneg _, ?_⟩⟩
  have hpref := ramp_hold_prefix hh.le hs (show 0 ≤ K by unfold K; positivity)
    (mul_nonneg hβ hm) (rampWork_integrable hw hz) hg hr hl ht.2
  refine (he.rampWork_le h₀ hw hz ht).trans (hpref.trans_eq ?_)
  unfold K
  have hc : h * (p / h) = p := mul_div_cancel₀ _ hh.ne'
  linarith only [congrArg (fun x => 2 * x * Real.sqrt M) hc]

/-- Enlarge the coefficients without changing the path or the supremum. -/
theorem RawEnergy.mono {A B A' B' p' : ℝ} {E : ℝ → ℝ}
    (he : RawEnergy q h s A B p z E) (hA : A ≤ A') (hB : B ≤ B') (hp : p ≤ p') :
    RawEnergy q h s A' B' p' z E := by
  obtain ⟨M, hM, hae, hu⟩ := he
  refine ⟨M, hM, hae, fun t ht => ⟨(hu t ht).1, ?_⟩⟩
  have hm : 0 ≤ M := (hu t ht).1.trans (hM.1 (mem_image_of_mem _ ht))
  exact (hu t ht).2.trans (add_le_add_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA hm) hB)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
        (Real.sqrt_nonneg _))) _)

/-- The constants used by the terminal switch may be chosen independently
of the initial datum in the hold coefficient. -/
theorem RawEnergy.ramp_bounds {C₀ C K J : ℝ} {E : ℝ → ℝ}
    (he : RawEnergy q h s (h * α + s * β) (h * R) p z E)
    (hh : 0 ≤ h) (hs : 0 ≤ s)
    (hα : α ≤ C₀ * (1 + K ^ 4)) (hβ : β ≤ C₀ * (1 + J ^ 4))
    (hR : R ≤ C * (K + K ^ 2) ^ 2) :
    RawEnergy q h s (C₀ * (h * (1 + K ^ 4) + s * (1 + J ^ 4)))
      (C * (h * (K + K ^ 2) ^ 2)) p z E := by
  refine he.mono ?_ ?_ le_rfl
  · exact (add_le_add (mul_le_mul_of_nonneg_left hα hh)
      (mul_le_mul_of_nonneg_left hβ hs)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hR hh).trans_eq (by ring)

/-- One explicit choice for the switch is C₀ = 1, C = 2,
J = max 1 β and K = max 1 (max α R). -/
theorem RawEnergy.ramp_standard {E : ℝ → ℝ}
    (he : RawEnergy q h s (h * α + s * β) (h * R) p z E)
    (hh : 0 ≤ h) (hs : 0 ≤ s) :
    let K := max 1 (max α R)
    let J := max 1 β
    RawEnergy q h s (1 * (h * (1 + K ^ 4) + s * (1 + J ^ 4)))
      (2 * (h * (K + K ^ 2) ^ 2)) p z E := by
  let K := max 1 (max α R)
  let J := max 1 β
  have hk : 1 ≤ K := le_max_left _ _
  have hj : 1 ≤ J := le_max_left _ _
  have hak : α ≤ K := (le_max_left α R).trans (le_max_right _ _)
  have hrk : R ≤ K := (le_max_right α R).trans (le_max_right _ _)
  have hbj : β ≤ J := le_max_right _ _
  refine he.ramp_bounds (K := K) (J := J) hh hs ?_ ?_ ?_
  · linarith only [hak, le_self_pow₀ hk (by decide : 4 ≠ 0)]
  · linarith only [hbj, le_self_pow₀ hj (by decide : 4 ≠ 0)]
  · have h := le_self_pow₀ (hk.trans (le_add_of_nonneg_right (sq_nonneg K))) (by decide : 2 ≠ 0)
    linarith only [hrk, h, sq_nonneg K, sq_nonneg (K + K ^ 2)]

end NavierStokes.Domain
