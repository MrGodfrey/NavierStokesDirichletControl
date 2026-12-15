module

public import NavierStokes.Equations.RegularTimes
public import NavierStokes.Spaces.Partition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar weak derivative determines every time increment

The weak equation is posed strictly inside the interval. Continuity
recovers the endpoint pairing with no assumption about its derivative
there. The compact primitive argument uses only mean-zero tests.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokes.Energy

variable {a b : ℝ} {g r : ℝ → ℝ}

theorem compact_primitive (hab : a < b) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ioo a b)
    (hm : (∫ t in Ioo a b, g t) = 0) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo a b ∧ deriv χ = g := by
  obtain ⟨c,hc'⟩ := nonempty_Ioo.mpr hab
  let K := insert c (tsupport g)
  have hk : IsCompact K := hc.isCompact.insert _
  have hsK : K ⊆ Ioo a b := insert_subset hc' hs
  obtain ⟨l,hl⟩ := hk.exists_isLeast (insert_nonempty _ _)
  obtain ⟨u,hu⟩ := hk.exists_isGreatest (insert_nonempty _ _)
  have ha : a < l := (hsK hl.1).1
  have hb : u < b := (hsK hu.1).2
  have hlr : l ≤ u := hl.2 hu.1
  let χ := fun t => ∫ x in a..t, g x
  have hd (t : ℝ) : HasDerivAt χ (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable a t)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have he : deriv χ = g := funext fun t => (hd t).deriv
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,he.symm ▸ hg⟩
  have htotal : (∫ x, g x) = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => image_eq_zero_of_notMem_tsupport (f := g) fun hx' => hx (hs hx')).symm.trans hm
  have hz : Function.support χ ⊆ Icc l u := by
    intro t ht
    change χ t ≠ 0 at ht
    by_contra hout
    apply ht
    unfold χ
    rcases not_and_or.mp hout with hlo | hhi
    · have hcon : EqOn g (fun _ => (0 : ℝ)) (uIcc a t) := by
        intro x hx
        exact image_eq_zero_of_notMem_tsupport fun h =>
          (hx.2.trans_lt (max_lt ha (lt_of_not_ge hlo))).not_ge (hl.2 (mem_insert_of_mem c h))
      rw [intervalIntegral.integral_congr hcon]
      simp
    · have hut := lt_of_not_ge hhi
      rw [intervalIntegral.integral_of_le (ha.le.trans (hlr.trans hut.le))]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans htotal
      intro x hx
      exact image_eq_zero_of_notMem_tsupport fun h =>
        hx ⟨(hs h).1,(hu.2 (mem_insert_of_mem c h)).trans hut.le⟩
  exact ⟨χ,hχ,HasCompactSupport.of_support_subset_isCompact isCompact_Icc hz,
    (closure_minimal hz isClosed_Icc).trans (Icc_subset_Ioo ha hb),he⟩

theorem constant_of_weak_zero (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo a b →
      (∫ t in Ioo a b, deriv χ t * g t) = 0) :
    ∃ c : ℝ, ∀ t ∈ Icc a b, g t = c := by
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hab
  obtain ⟨φ,V,hφ,hc,hs,hb,_,hxV,hV⟩ := smooth_plateau (isCompact_singleton (x := x))
    isOpen_Ioo (singleton_subset_iff.mpr hx)
  have hpos : 0 < ∫ t in Ioo a b, φ t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => ht (hs h)]
    exact hφ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
      (fun x => (hb x).1) (by rw [hV x (hxV rfl)]; exact one_ne_zero)
  let c := (∫ t in Ioo a b, φ t * g t) / (∫ t in Ioo a b, φ t)
  have htest (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
      (hsψ : tsupport ψ ⊆ Ioo a b) : (∫ t, ψ t • (g t - c)) = 0 := by
    let m := (∫ t in Ioo a b, ψ t) / (∫ t in Ioo a b, φ t)
    let f := fun t => ψ t - m * φ t
    have hf : ContDiff ℝ ∞ f := hψ.sub (contDiff_const.mul hφ)
    have hf' : Function.support f ⊆ tsupport ψ ∪ tsupport φ := by
      intro t ht
      by_contra hs'
      obtain ⟨hp,hq⟩ := not_or.mp hs'
      exact ht (by simp only [f,image_eq_zero_of_notMem_tsupport hp,
        image_eq_zero_of_notMem_tsupport hq,mul_zero,sub_zero])
    have hi : IntegrableOn ψ (Ioo a b) := hψ.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hj : IntegrableOn φ (Ioo a b) := hφ.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hm : (∫ t in Ioo a b, f t) = 0 := by
      unfold f
      rw [integral_sub hi (hj.const_mul m),integral_const_mul,div_mul_cancel₀ _ hpos.ne',sub_self]
    obtain ⟨χ,hχ,hcχ,hsχ,hd⟩ := compact_primitive hab hf
      (HasCompactSupport.of_support_subset_isCompact (hcψ.isCompact.union hc.isCompact) hf')
      ((closure_minimal hf' (hcψ.isCompact.union hc.isCompact).isClosed).trans
        (union_subset hsψ hs)) hm
    have hχ' := h χ hχ hcχ hsχ
    rw [hd] at hχ'
    have hp : IntegrableOn (fun t => ψ t * g t) (Ioo a b) :=
      (hψ.continuous.continuousOn.mul hg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hq : IntegrableOn (fun t => φ t * g t) (Ioo a b) :=
      (hφ.continuous.continuousOn.mul hg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    simp only [f,sub_mul,mul_assoc] at hχ'
    rw [integral_sub hp (hq.const_mul m),integral_const_mul] at hχ'
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) (fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport (f := ψ) (fun h => ht (hsψ h)),zero_smul])]
    simp only [smul_eq_mul,mul_sub]
    rw [integral_sub hp (hi.mul_const c),integral_mul_const]
    convert hχ' using 2
    unfold m c
    ring
  have hi : IntegrableOn (fun t => g t - c) (Ioo a b) :=
    (hg.sub continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn htest
  have he : g =ᵐ[volume.restrict (Icc a b)] fun _ => c := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact hae.mono fun _ ht hs => sub_eq_zero.mp (ht hs)
  exact ⟨c,fun _ ht => Measure.eqOn_Icc_of_ae_eq volume hab.ne he hg continuousOn_const ht⟩

/-- A scalar weak equation on the open interval gives an identity on
the closed interval, including both endpoint values. -/
theorem integrated_weak (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hr : IntegrableOn r (Ioo a b))
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo a b →
      (∫ t in Ioo a b, -deriv χ t * g t + χ t * r t) = 0) :
    ∀ s ∈ Icc a b, g s + (∫ t in Ioo a s, r t) = g a := by
  let R := fun t => ∫ x in a..t, r x
  have hr' : IntervalIntegrable r volume a b := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hr
  have hac : AbsolutelyContinuousOnInterval R a b :=
    hr'.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hR : ContinuousOn R (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact hac.continuousOn
  have hd : deriv R =ᵐ[volume.restrict (Ioo a b)] r := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hr'.ae_hasDerivAt_integral] with t ht ht'
    exact (ht (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht') a (by simp)).deriv
  have hz (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
      (hs : tsupport χ ⊆ Ioo a b) :
      (∫ t in Ioo a b, deriv χ t * (g t + R t)) = 0 := by
    have hcχ : AbsolutelyContinuousOnInterval χ a b :=
      (hχ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn.absolutelyContinuousOnInterval
    have ha : χ a = 0 :=
      image_eq_zero_of_notMem_tsupport fun ht => left_notMem_Ioo (hs ht)
    have hb : χ b = 0 :=
      image_eq_zero_of_notMem_tsupport fun ht => right_notMem_Ioo (hs ht)
    have he := hcχ.integral_mul_deriv_eq_deriv_mul hac
    rw [intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,ha,hb,
      zero_mul,zero_mul,sub_zero,zero_sub] at he
    have hEq : (∫ t in Ioo a b, χ t * r t) =
        -(∫ t in Ioo a b, deriv χ t * R t) := by
      refine Eq.trans ?_ he
      exact integral_congr_ae (hd.symm.mono fun t ht => congrArg (χ t * ·) ht)
    have hgχ : IntegrableOn (fun t => deriv χ t * g t) (Ioo a b) :=
      ((hχ.continuous_deriv (by simp)).continuousOn.mul hg).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hRχ : IntegrableOn (fun t => deriv χ t * R t) (Ioo a b) :=
      ((hχ.continuous_deriv (by simp)).continuousOn.mul hR).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hχr : IntegrableOn (fun t => χ t * r t) (Ioo a b) :=
      (IntegrableOn.continuousOn_mul hχ.continuous.continuousOn
        ((integrableOn_Icc_iff_integrableOn_Ioo (f := r)).mpr hr) isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hi := h χ hχ hc hs
    simp only [neg_mul] at hi
    have hn : IntegrableOn (fun t => -(deriv χ t * g t)) (Ioo a b) := hgχ.neg
    rw [integral_add hn hχr,integral_neg,hEq] at hi
    simp only [mul_add]
    rw [integral_add hgχ hRχ]
    linarith only [hi]
  obtain ⟨c,hc⟩ := constant_of_weak_zero hab (hg.add hR) hz
  intro s hs
  have he := (hc s hs).trans (hc a (left_mem_Icc.mpr hab.le)).symm
  simpa only [R,Pi.add_apply,intervalIntegral.integral_same,add_zero,
    intervalIntegral.integral_of_le hs.1,integral_Ioc_eq_integral_Ioo] using he

end NavierStokes.Energy
