module

public import NavierStokes.Strong.Background
public import NavierStokes.Strong.Smoothing
public import NavierStokes.Strong.DualBound
import Mathlib.Tactic.Linarith

/-! # Uniform local setting for all oscillatory controls on a single window -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open Linear Domain

variable {n : ℕ} {D : Domain n} {u : D.Path} {p q T a b s M : ℝ}
    {G : Background n} {hd : n = 2 ∨ n = 3}

set_option maxHeartbeats 650000

theorem Window.local_reference (h : Window D u p q T) (hd : n = 2 ∨ n = 3)
    (hp : p < q) (hq : q ≤ T) :
    ∃ c ∈ Ioc p q, ∃ U : ℝ → D.VGraph, ContinuousOn U (Icc p c) ∧
      EqOn u (D.VEmbed ∘ U) (Icc p c) ∧
      ∀ a b, p ≤ a → a < b → b ≤ c → D.Free (D.VEmbed ∘ U) a b := by
  have hv := h.values p (left_mem_Icc.mpr hp.le)
  rw [← D.range_VEmbed] at hv
  obtain ⟨x,hx⟩ := hv
  obtain ⟨N,_,hn,_,L,hL,hl⟩ := short_solver D hd (norm_nonneg x)
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hp (lt_add_of_pos_right p hL))
  obtain ⟨hcq,hcl⟩ := lt_min_iff.mp hc'
  obtain ⟨R,⟨S⟩⟩ := hl hc.le (by linarith only [hcl])
  have k := S.free_solution (le_refl ‖x‖)
  exact ⟨c,⟨hc,hcq.le⟩,_,k.continuous,
    k.eq_free hn (LerayHopf.shorten h.restart (hcq.le.trans hq)) hx,
    fun _ _ ha hab hb => k.free_on hn ha hab hb (ae_of_all _ fun _ => rfl)⟩

/-- The reference velocity, linearized equations and all nonlinear solutions
are compared pointwise in time, including endpoints. -/
def Available (D : Domain n) (hd : n = 2 ∨ n = 3) (u : D.Path) (G : Background n)
    (p q : ℝ) : Prop :=
  ∀ {a b : ℝ}, p ≤ a → a < b → b ≤ q →
    ∀ {F : NavierStokes.Force n} (hf : Continuous F) {z : D.VGraph},
      ‖z‖ ≤ 1 → ‖body D hf a b‖ ≤ 1 →
      ∃ (v : D.Path) (w : ℝ → D.VGraph) (d : ℝ → D.Velocity) (Q : Force D.Velocity a b),
        D.LerayHopf (u a + D.VEmbed z) F v a b ∧
        (∀ t ∈ Icc a b, v t = u t + D.VEmbed (w t)) ∧
        Perturbation hd (G.forward D) a b z (Pressure.bodySlice D hf) w d Q
          (max ‖z‖ ‖body D hf a b‖) ∧ Propagates w (Pressure.bodySlice D hf) a b

theorem Window.available (h : Window D u p q T) (hd : n = 2 ∨ n = 3)
    (hp : p < q) (hq : q ≤ T) (G : Background n)
    (hg : ∀ t ∈ Icc p q, ⇑(u t) =ᵐ[D.bulk] fun x => G.field (t,x)) :
    ∃ c ∈ Ioc p q, Available D hd u G p c := by
  obtain ⟨y,hy,U,hU,he,hf⟩ := h.local_reference hd hp hq
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hU
  have hk := (norm_nonneg _).trans (hK p (left_mem_Icc.mpr hy.1.le))
  obtain ⟨L,hL,hl⟩ := control D hd (show 1 ≤ K+1 by linarith)
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hy.1 (lt_add_of_pos_right p hL))
  obtain ⟨hcy,hcl⟩ := lt_min_iff.mp hc'
  refine ⟨c,⟨hc,hcy.le.trans hy.2⟩,fun {a b} ha hab hb {F} hF {z} hz hbody => ?_⟩
  have hby := hb.trans hcy.le
  have hB : Linearizes hd (G.forward D) U a b := by
    apply G.linearizes D hd
    intro t ht
    have ht' := Icc_subset_Icc ha hby (Ioo_subset_Icc_self ht)
    have hh : D.massInclusion (U t) = u t := (he ht').symm
    rw [hh]
    exact hg t (Icc_subset_Icc le_rfl hy.2 ht')
  have hax : a ∈ Icc p y := ⟨ha,hab.le.trans hby⟩
  obtain ⟨v,w,d,Q,hs,hw,hp,hq⟩ := hl hab (by linarith only [ha,hb,hcl]) hF
    (hf a b ha hab hby) hB ((hK a hax).trans (le_add_of_nonneg_right zero_le_one))
    ((norm_add_le _ z).trans (add_le_add (hK a hax) hz)) (hbody.trans (by linarith))
  rw [map_add,show D.VEmbed (U a) = u a from (he hax).symm] at hs
  refine ⟨_,w,d,Q,hs,fun t ht => ?_,hp,hq⟩
  rw [Function.comp_apply,hw ht,Pi.add_apply,map_add,he (Icc_subset_Icc ha hby ht)]
  rfl

theorem Window.prepare (h : Window D u p q T) (hd : n = 2 ∨ n = 3)
    (hp : p < q) (hq : q ≤ T) :
    ∃ (G : Background n) (M c : ℝ), c ∈ Ioc p q ∧ HasCompactSupport G.field ∧
      EqOn (field u) G.field (Icc p q ×ˢ closure D.carrier) ∧ 0 ≤ M ∧
      BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.forward D) p q M ∧
      Available D hd u G p c := by
  obtain ⟨G,hc,he,hg⟩ := h.background
  obtain ⟨M,hM,hb⟩ := forward_bound G D p q
  obtain ⟨c,ht,ha⟩ := h.available hd hp hq G hg
  exact ⟨G,M,c,ht,hc,he,hM,hb,ha⟩

end NavierStokes.Strong
