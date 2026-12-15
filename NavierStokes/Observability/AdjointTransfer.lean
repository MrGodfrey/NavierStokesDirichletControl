module

public import NavierStokes.Observability.AdjointInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Transfer of the compact-interval balance to the whole slab

The auxiliary terms are only locally integrable in time. Their signed
difference is removed on each compact interval. The resulting positive
term is integrable on the whole interval by exhaustion.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {l L s a b M : ℝ} {O : Domain d} {W : Set (Point d)}

theorem balance_transfer {P V G E H : ℝ → ℝ} {B C : ℝ} (hl : 0 < l)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (h₀ : Tendsto E (𝓝[>] 0) (𝓝 0))
    (h₁ : Tendsto E (𝓝[<] l) (𝓝 0)) (hn : ∀ t ∈ Ioo 0 l, 0 ≤ P t)
    (hp : ∀ t ∈ Ioo 0 l, 0 ≤ H t) (hi : IntegrableOn H (Ioc 0 l))
    (he : ∀ t ∈ Ioo 0 l, P t + B*V t ≤ B*G t + C*H t)
    (h : ∀ a b, a ≤ b → Icc a b ⊆ Ioo 0 l →
      IntegrableOn P (Ioc a b) ∧ IntegrableOn V (Ioc a b) ∧ IntegrableOn G (Ioc a b) ∧
      (∫ t in Ioc a b, G t) + (E b - E a) ≤ ∫ t in Ioc a b, V t) :
    IntegrableOn P (Ioc 0 l) ∧ (∫ t in Ioc 0 l, P t) ≤ C * ∫ t in Ioc 0 l, H t := by
  have hj : ∀ᵐ t ∂volume.restrict (Ioc 0 l), 0 ≤ H t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hp t ht
  refine open_estimate (E := fun t => B*E t) hl ?_ ?_ hn ?_
  · simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul h₀
  · simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul h₁
  intro a b hab hI
  obtain ⟨hP,hV,hG,hm⟩ := h a b hab hI
  have hs := (Ioc_subset_Icc_self.trans hI).trans Ioo_subset_Ioc_self
  have hd := setIntegral_mono_on (hP.add (hV.const_mul B))
    ((hG.const_mul B).add ((hi.mono_set hs).const_mul C)) measurableSet_Ioc
    (fun t ht => he _ (hI (Ioc_subset_Icc_self ht)))
  rw [integral_add' hP (hV.const_mul B),integral_add' (hG.const_mul B)
    ((hi.mono_set hs).const_mul C),integral_const_mul,integral_const_mul,integral_const_mul] at hd
  have hsub := setIntegral_mono_set hi hj (ae_of_all _ fun _ ht => hs ht)
  refine ⟨hP,?_⟩
  linarith only [hd,mul_le_mul_of_nonneg_left hm hB,mul_le_mul_of_nonneg_left hsub hC]

namespace Slab

variable (S : Slab D M l)

def error (O : Domain d) (W : Set (Point d)) (L s t : ℝ) :=
  S.weightedGrad O L s t + S.weightedK L s t + S.obs W t

theorem error_nonneg (O : Domain d) (W : Set (Point d)) (L s : ℝ)
    {t : ℝ} (ht : t ∈ Ioo 0 l) : 0 ≤ S.error O W L s t :=
  add_nonneg (add_nonneg (S.weightedGrad_nonneg O L s t) (S.weightedK_nonneg L s ht))
    (S.obs_nonneg W t)

theorem mass_nonneg (L : ℝ) (hs : l^4+l^8 ≤ s) (t : ℝ) (ht : t ∈ Ioo 0 l) :
    0 ≤ S.mass L s t := by
  have hq := zero_le_one.trans (one_le_q hs ht)
  exact mul_nonneg (by positivity) (velocityObservation_nonneg _ _ _)

theorem mass_compact (L s : ℝ) (hi : Icc a b ⊆ Ioo 0 l) :
    IntegrableOn (S.mass L s) (Ioc a b) := by
  have h₁ := q_cont s l
  have hw : ContinuousOn (fun t => Real.exp (-2*A L (q s l t) 0) * q s l t ^ 3) (Ioo 0 l) := by
    unfold A
    fun_prop
  have hV : ContinuousOn (fun t => velocityObservation D univ (S.u t)) (Ioo 0 l) := by
    have hj : Regular (Ioo 0 l) (fun t x => ∑ i, S.u t i x ^ 2) :=
      ⟨isOpen_Ioo,fun t ht x => ContDiffAt.sum fun i _ =>
        ((S.velocity i).smooth t ht x).pow 2⟩
    simp only [velocityObservation,Measure.restrict_univ]
    exact hj.integral_cont D
  exact (((hw.mul hV).mono hi).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self

end Slab

end NavierStokes.Observability.Heat
