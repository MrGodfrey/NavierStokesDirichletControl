module

public import NavierStokes.Linear.WeightedInterval
public import NavierStokes.Observability.HeatEndpoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An arbitrarily small coefficient for high norms of the adjoint

The estimate on a compact interval starts from half its left
endpoint. This keeps the second cutoff bounded below on that
interval. Then exhaust the full interval using nonnegativity.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace NavierStokes.Linear.Weighted

open Observability

variable {U W D W₁ D₁ G : ℝ → ℝ} {K L κ δ a b l t C ε : ℝ}

def high (κ L l : ℝ) (G : ℝ → ℝ) (t : ℝ) := theta κ L l t / radius κ l t ^ 2 * G t

theorem high_cont (hκ : 1 ≤ κ) (L : ℝ) (hg : ContinuousOn G (Ioo 0 l)) :
    ContinuousOn (high κ L l G) (Ioo 0 l) := by
  intro t ht
  have hr := zero_lt_one.trans_le (radius_lower hκ ht)
  have h : ContinuousAt (radius κ l) t := (q_deriv _ ht).continuousAt
  exact ((theta_deriv κ L ht).continuousAt.div
    (h.pow 2) (pow_ne_zero _ hr.ne')).continuousWithinAt.mul (hg t ht)

theorem Pair.estimate (h : Pair K l U W D W₁ D₁)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hsmall : (K+1)*δ ≤ 1/4)
    (hκ : threshold K L δ ≤ κ) (hL : 8 ≤ L) (hl : l ∈ Ioc 0 1)
    (hC : 0 ≤ C) (hg : ContinuousOn G (Ioo 0 l))
    (hg' : ∀ t ∈ Ioo 0 l, G t ∈ Icc 0 (C * total W D W₁ D₁ t)) :
    IntegrableOn (high κ L l G) (Ioc 0 l) ∧
      (∫ t in Ioc 0 l, high κ L l G t) ≤ 64*C*K*δ*(∫ t in Ioc 0 l, Weighted.mass κ L l U t) := by
  have hk := one_of_threshold hκ
  have hk' := zero_le_one.trans hK
  have hu (t) (ht : t ∈ Ioo 0 l) := (h.base t ht).mass
  have hm := mass_integrable hk hL h.mass hu
  have hm' : 0 ≤ᵐ[volume.restrict (Ioc 0 l)] Weighted.mass κ L l U := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using mass_nonneg hk L ht (hu t ht)
  refine Heat.open_estimate (E := fun _ => 0) hl.1 tendsto_const_nhds tendsto_const_nhds ?_ ?_
  · intro t ht
    exact mul_nonneg (div_nonneg (theta_pos ..).le (sq_nonneg _)) (hg' t ht).1
  intro s b hsb hsub
  have hs := (hsub (left_mem_Icc.mpr hsb)).1
  have hb := (hsub (right_mem_Icc.mpr hsb)).2
  let a := s/2
  have ha : 0 < a := half_pos hs
  have has : a ≤ s := (half_lt_self hs).le
  have hab := has.trans hsb
  have hac : Icc a b ⊆ Ioo 0 l := fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hst : Ioc s b ⊆ Ioc a b := Ioc_subset_Ioc_left has
  let F (t : ℝ) := 1/4*second a κ L l t*total W D W₁ D₁ t
  have hi : IntegrableOn F (Ioc a b) := by
    have hq : ContinuousOn (second a κ L l) (Icc a b) :=
      fun t ht => (second_deriv hk a L (hac ht)).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul hq).mul (h.total_cont.mono hac)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := hac (Ioc_subset_Icc_self ht)
    have hq := (second_factor hK hδ hκ hl.2 ht' ha ht.1.le).pos
    exact mul_nonneg (mul_nonneg (by norm_num) hq) (h.total_nonneg ht')
  have hh := ((high_cont hk L hg).mono hsub).integrableOn_Icc (μ := volume)
  have hj := hh.mono_set Ioc_subset_Icc_self
  refine ⟨hj,?_⟩
  rw [sub_self,add_zero]
  have hle : (∫ t in Ioc s b, high κ L l G t) ≤ 64*C*(∫ t in Ioc s b, F t) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hj ((hi.mono_set hst).const_mul _) measurableSet_Ioc
    intro t ht
    have ht' := hsub (Ioc_subset_Icc_self ht)
    have hh' := second_lower κ L l ha (show 2*a ≤ t by unfold a; linarith [ht.1])
    rw [high]
    refine (mul_le_mul hh' (hg' t ht').2 (hg' t ht').1
      ((div_nonneg (theta_pos ..).le (sq_nonneg _)).trans hh')).trans_eq ?_
    unfold F
    ring
  refine hle.trans ?_
  rw [mul_assoc (64*C),mul_assoc (64*C),mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (setIntegral_mono_set hi hn (ae_of_all _ fun _ ht => hst ht)).trans ?_
  refine (h.compact hK hδ hsmall hκ hl.2 hab hac).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hm hm'
    (ae_of_all _ fun _ ht => Ioc_subset_Ioc ha.le hb.le ht)) (by positivity)

theorem choose_delta (hK : 1 ≤ K) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (K+1)*δ ≤ 1/4 ∧ 64*C*K*δ ≤ ε := by
  have hk := zero_lt_one.trans_le hK
  have hc := zero_lt_one.trans_le hC
  refine ⟨min ((1/4)/(K+1)) (ε/(64*C*K)),by positivity,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

end NavierStokes.Linear.Weighted
