module

public import NavierStokes.Three.WallAdjoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform dual action of a layer on the reflected interval -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Three

open Domain Domain.TubeWidth Linear Linear.Smoothing Strong

variable {D : Domain 3} {κ : ℝ}

theorem layer_tests (G : Background 3) (T : D.TubeWidth) (p q : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h B δ : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    0 ≤ B → 0 < δ → ∀ {U Z : D.Path} {u w : ℝ → Point 3 → Point 3},
    ContinuousOn u.uncurry (Ioo a (a+3*h/4) ×ˢ D.carrier) →
    ContinuousOn w.uncurry (Ioo a (a+3*h/4) ×ˢ D.carrier) →
    (∀ t ∈ Ioo a (a+3*h/4), OuterSize T δ B (u t)) →
    (∀ t ∈ Ioo a (a+3*h/4), LayerSize T κ δ B (w t)) →
    (∀ t ∈ Ioo a (a+3*h/4), ⇑(U t) =ᵐ[D.bulk] u t) →
    (∀ t ∈ Ioo a (a+3*h/4), ⇑(Z t) =ᵐ[D.bulk] u t + w t) →
    LayerTests D G a h U Z (C * (h/8)⁻¹^N * (B^2 * δ^2)) := by
  obtain ⟨C,hC,N,hN⟩ := field_order_two D G p q
  obtain ⟨M,hM,hm⟩ := density_integral T hκ
  refine ⟨max 1 (M*C),le_max_left ..,N,?_⟩
  intro a h B δ ha hb hh hB hδ U Z u w hu hw ho hl hU hZ y v l hy hv
  let s := a+7*h/8
  let c := a+3*h/4
  have htime (t) (ht : t ∈ Ioo a c) : reflect a s t ∈ Ioo a s := by
    unfold reflect s
    unfold c at ht
    constructor <;> linarith [ht.1,ht.2,hh.1]
  let R := fun t x => jointD D (Ioo a s) (testField D v) (reflect a s t,x)
  let g := fun p : SpaceTime 3 => density (R p.1 p.2) (u p.1 p.2) (w p.1 p.2)
  let L := max 1 (M*C) * (h/8)⁻¹^N * (B^2 * δ^2)
  have hp := hh.1
  have hc := zero_le_one.trans hC
  have hL : 0 ≤ L := by unfold L; positivity
  have hr := (Background.orders (B := G.reverse a s) (Or.inr rfl) hv).1
  have he (t) (ht : t ∈ Ioo a c) :
      LayerTest D a s U Z v t = (∫ x, g (t,x) ∂D.bulk) ∧
      |∫ x, g (t,x) ∂D.bulk| ≤ L := by
    obtain ⟨ha,hv,hz⟩ := adjoint_at (T := T) hr (htime t ht) (hN ha hb hh hy hv t ht)
    refine ⟨stress_density (L := R t) (by positivity) ha hv (hU t ht) (hZ t ht),?_⟩
    apply (hm hδ (by positivity) hB hz (ho t ht) (hl t ht)).trans
    rw [← mul_assoc M]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
      (by positivity)) (by positivity)
  have hd : ContinuousOn (jointD D (Ioo a s) (testField D v)) (Ioo a s ×ˢ closure D.carrier) :=
    ((field_smooth isOpen_Ioo hr).fderivWithin (m:=∞)
      (isOpen_Ioo.uniqueDiffOn.prod D.uniqueDiffOn_closure) (by simp)).continuousOn
  have hR : ContinuousOn (fun p : SpaceTime 3 => R p.1 p.2) (Ioo a c ×ˢ D.carrier) :=
    hd.comp (f := fun p : SpaceTime 3 => (reflect a s p.1,p.2))
      ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨htime _ hp.1,subset_closure hp.2⟩)
  have hg : ContinuousOn g (Ioo a c ×ˢ D.carrier) :=
    ((hR.clm_apply (continuousOn_const.prodMk hw)).inner (hu.add hw)).add
      ((hR.clm_apply (continuousOn_const.prodMk hu)).inner hw)
  have hm : AEStronglyMeasurable g ((timeMeasure a c).prod D.bulk) := by
    rw [timeMeasure,Domain.bulk,Measure.prod_restrict]
    exact hg.aestronglyMeasurable (measurableSet_Ioo.prod D.isOpen.measurableSet)
  have hbound : ∀ᵐ t ∂timeMeasure a c, ‖∫ x, g (t,x) ∂D.bulk‖ ≤ L :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => by rw [Real.norm_eq_abs]; exact (he t ht).2
  refine Captured.congr (f := fun t => ∫ x, g (t,x) ∂D.bulk)
    ⟨(integrable_const L).mono' hm.integral_prod_right' hbound,?_⟩ (fun t ht => (he t ht).1.symm)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const L) hbound).trans ?_
  rw [timeMeasure,setIntegral_const,Real.volume_real_Ioo_of_le (by unfold c; linarith),smul_eq_mul]
  exact mul_le_of_le_one_left hL (by unfold c; linarith [hh.2])

end NavierStokes.Three
