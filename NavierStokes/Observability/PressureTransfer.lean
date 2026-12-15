module

public import NavierStokes.Observability.PressureIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Local pressure observations by time integration by parts

The time primitive J is required to be C¹ only on (0,l). Symmetric
truncation removes both endpoint terms before any integrability at the
endpoints is known.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {L s l δ R C : ℝ} {G J J' H V K : ℝ → ℝ}

private theorem primitive_interval (hδ : 0 < δ) (hδ' : δ ≤ l-δ)
    (hR : R = q s l δ) (hn : R ≠ 0)
    (hd : ∀ t ∈ Ioo 0 l, HasDerivAt J (J' t) t) (hj : ContinuousOn J' (Ioo 0 l))
    (L : ℝ) :
    let U := fun t => pClip L (q s l t) R * J' t + pSlope L (q s l t) R (q₁ s l t) * J t
    IntegrableOn U (Ioc δ (l-δ)) ∧ (∫ t in Ioc δ (l-δ), U t) = 0 := by
  have hi : Icc δ (l-δ) ⊆ Ioo 0 l :=
    fun _ ht => ⟨hδ.trans_le ht.1,ht.2.trans_lt (sub_lt_self _ hδ)⟩
  have hc : ContinuousOn J (Ioo 0 l) := fun _ ht => (hd _ ht).continuousAt.continuousWithinAt
  have hu := (((pClip_cont L R s l).mul hj).add ((pSlope_cont L R s l).mul hc)).mono hi
  have he := (hu.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  refine ⟨he,?_⟩
  rw [← intervalIntegral.integral_of_le hδ']
  have hder : ∀ t ∈ uIcc δ (l-δ),
      HasDerivAt (fun t => pClip L (q s l t) R * J t)
        (pClip L (q s l t) R * J' t + pSlope L (q s l t) R (q₁ s l t) * J t) t := by
    rw [uIcc_of_le hδ']
    intro t ht
    rw [add_comm]
    exact (pClip_deriv L R s (hi ht)).mul (hd _ (hi ht))
  have he' := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ').mpr he)
  subst R
  obtain ⟨h₁,h₂⟩ := pClip_ends L s l δ hn
  simpa only [h₁,h₂,zero_mul,sub_zero] using he'

theorem local_transfer (L : ℝ) (hl : 0 < l) (hs : l^4+l^8 ≤ s)
    (hg : ContinuousOn G (Ioo 0 l)) (hn : ∀ t ∈ Ioo 0 l, 0 ≤ G t)
    (hd : ∀ t ∈ Ioo 0 l, HasDerivAt J (J' t) t) (hj : ContinuousOn J' (Ioo 0 l))
    (hh : IntegrableOn H (Ioc 0 l)) (hp : ∀ t ∈ Ioo 0 l, 0 ≤ H t)
    (hb : ∀ t ∈ Ioo 0 l, ∀ R, q s l t ≤ R →
      pClip L (q s l t) R * G t +
        (pClip L (q s l t) R * J' t + pSlope L (q s l t) R (q₁ s l t) * J t) ≤ H t) :
    let P := fun t => pW L (q s l t) * G t
    IntegrableOn P (Ioc 0 l) ∧ (∫ t in Ioc 0 l, P t) ≤ 2 * ∫ t in Ioc 0 l, H t := by
  have h₀ : 0 ≤ s := le_trans (by positivity) hs
  have h₁ : ∀ᵐ t ∂volume.restrict (Ioc 0 l), 0 ≤ H t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hp _ ht
  refine open_estimate (E := fun _ => 0) hl tendsto_const_nhds tendsto_const_nhds
    (fun t ht => mul_nonneg (by unfold pW; positivity) (hn t ht)) ?_
  intro a b hab hi
  obtain ⟨δ,hδ,ha,hb',hr⟩ := symmetric_interval h₀ hab hi
  have hδ' := (ha.trans hab).trans hb'
  have hsub : Ioc a b ⊆ Ioc δ (l-δ) := Ioc_subset_Ioc ha hb'
  have hI : Icc δ (l-δ) ⊆ Ioo 0 l :=
    fun _ ht => ⟨hδ.trans_le ht.1,ht.2.trans_lt (sub_lt_self _ hδ)⟩
  have hI' := (Ioc_subset_Icc_self.trans hI).trans Ioo_subset_Ioc_self
  let R := q s l δ
  have hR := zero_lt_one.trans_le (one_le_q hs (hI (left_mem_Icc.mpr hδ')))
  obtain ⟨hu,he⟩ := primitive_interval hδ hδ' (R := R) rfl hR.ne' hd hj L
  have hf := ((((pClip_cont L R s l).mul hg).mono hI).integrableOn_Icc (μ := volume)).mono_set
    Ioc_subset_Icc_self
  have hw := ((((pW_cont L s l).mul hg).mono hi).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hm := setIntegral_mono_on (hf.add hu) (hh.mono_set hI') measurableSet_Ioc
    (fun t ht => hb t (hI (Ioc_subset_Icc_self ht)) R
      (symmetric_level h₀ hδ (Ioc_subset_Icc_self ht)))
  rw [integral_add' hf hu,he,add_zero] at hm
  have hf' : ∀ᵐ t ∂volume.restrict (Ioc δ (l-δ)), 0 ≤ pClip L (q s l t) R * G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := hI (Ioc_subset_Icc_self ht)
    exact mul_nonneg (pClip_nonneg L (one_le_q hs ht')
      (symmetric_level h₀ hδ (Ioc_subset_Icc_self ht))) (hn t ht')
  have he' := (setIntegral_mono_set hf hf' (ae_of_all _ fun _ ht => hsub ht)).trans
    (hm.trans (setIntegral_mono_set hh h₁ (ae_of_all _ fun _ ht => hI' ht)))
  refine ⟨hw,?_⟩
  rw [sub_zero,add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_const_mul]
  refine setIntegral_mono_on hw ((hf.mono_set hsub).const_mul 2) measurableSet_Ioc ?_
  intro t ht
  have ht' := Ioc_subset_Icc_self ht
  have he := pClip_lower L (one_le_q hs (hi ht')) (hr t ht')
  unfold R
  simp only [Pi.mul_apply]
  linarith only [mul_le_mul_of_nonneg_right he (hn t (hi ht'))]

/-- Reduce local pressure observations to unweighted velocity observations
and the globally weighted regularity estimate. -/
theorem pressure_transfer (hL : 8 ≤ L) (hl : 0 < l) (hs : l^4+l^8 ≤ s)
    (hg : ContinuousOn G (Ioo 0 l)) (hn : ∀ t ∈ Ioo 0 l, 0 ≤ G t)
    (hd : ∀ t ∈ Ioo 0 l, HasDerivAt J (J' t) t) (hj : ContinuousOn J' (Ioo 0 l))
    (hK : ∀ t ∈ Ioo 0 l, 0 ≤ K t) (hV : ∀ t ∈ Ioo 0 l, 0 ≤ V t)
    (hi : IntegrableOn (fun t => pQ L (q s l t) * K t) (Ioc 0 l))
    (hv : IntegrableOn V (Ioc 0 l)) (hC : 0 ≤ C)
    (he : ∀ t ∈ Ioo 0 l, ∃ E : ℝ, |J t| ≤ E ∧ G t + J' t ≤ E ∧ E^2 ≤ C * V t * K t) :
    let P := fun t => pW L (q s l t) * G t
    IntegrableOn P (Ioc 0 l) ∧ (∫ t in Ioc 0 l, P t) ≤
      2 * ((∫ t in Ioc 0 l, pQ L (q s l t) * K t) +
        clipCost L C * (∫ t in Ioc 0 l, V t)) := by
  rw [← integral_const_mul (clipCost L C),← integral_add' hi (hv.const_mul _)]
  refine local_transfer L hl hs hg hn hd hj (hi.add (hv.const_mul _)) ?_ ?_
  · intro t ht
    exact add_nonneg (mul_nonneg (by unfold pQ; positivity) (hK t ht))
      (mul_nonneg (clipCost_nonneg _ hC) (hV t ht))
  intro t ht R hR
  obtain ⟨E,h₁,h₂,h₃⟩ := he t ht
  exact pClip_control hL (one_le_q hs ht) hR (q₁_coarse hs ht) hC
    (hK t ht) (hV t ht) h₁ h₂ h₃

end NavierStokes.Observability.Heat
