module

public import NavierStokes.Control.LowerMomentum
public import NavierStokes.Control.MixedExistence
public import NavierStokes.Control.RampSolution
public import NavierStokes.Equations.Join
import Mathlib.Tactic.Linarith

/-!
# Reaching the homogeneous energy space from arbitrary admissible data

A mixed trajectory first reaches H¹ with a normal trace. On the second
segment the trace is removed. We wait a little longer before stopping
at a strong time so the endpoint belongs to V. Both segments retain
their original distributional equations, glued at the common value.
-/

@[expose] public section

open Set MeasureTheory Filter

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3) {Γ : Set (Point d)}
    {x : D.Velocity} {h T : ℝ}

include hd in
theorem lower_solution (y : D.NormalGraph Γ) (hh : 0 < h) (hT : h ≤ T) :
    ∃ (c : ℝ → D.Wall ℝ) (u : D.Path), D.NormalControlled Γ (D.normalEmbed Γ y) c u 0 T ∧
      (∀ᵐ t ∂timeMeasure 0 T, ContinuousWithinAt u (Icc 0 T) t) ∧
      ∀ᵐ t ∂timeMeasure 0 T, h ≤ t → u t ∈ D.V := by
  let _ : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  obtain ⟨U,z,hz,hF,h₀,hc,hw,he,hq,hE,hL⟩ := D.solveDrift_global hd (hh.le.trans hT)
    (D.lowerDrift_continuous hd y.val h).continuousOn (D.lowerLoad_memLp hd y.val h T)
    (subset_closure D.zero_mem_V)
  let L := liftPath (D.normalEmbed Γ y) 0 h
  have hl : Continuous L := continuous_liftPath _ _ _
  have hu : (U+L) 0 = D.normalEmbed Γ y := by
    rw [Pi.add_apply,h₀,zero_add]
    exact liftPath_start _ _ _
  have hweak := hw.add_continuous hl
  have hsum := D.lowerSum_memLp y h z hz
  have ha : ∀ᵐ t ∂timeMeasure 0 T, D.normalEmbed Γ (D.lowerSum y h z t) = (U+L) t := by
    filter_upwards [he] with t ht
    rw [D.lowerSum_fst,ht]
    rfl
  have hp := (hq.of_lower (y := y) hh hT hz).momentum
    ((Pressure.full_value_memLp (D.normalGraph_memLp hsum)).ae_eq ha) ha
    (ae_of_all _ fun t => D.normalEmbed_divFree Γ (D.lowerSum y h z t))
  obtain ⟨c,hc'⟩ := D.mixed_normalControlled (hh.trans_le hT) hsum ha hu
    (hc.add hl.continuousWithinAt) hweak hp
  have hg : Growth (U+L-L) T := by rw [add_sub_cancel_right]; exact hE.growth_L2 hL hF hz
  refine ⟨c,U+L,hc',hg.strong_ae hweak hl,?_⟩
  filter_upwards [he] with t ht hht
  rw [Pi.add_apply,show L t = 0 from liftPath_hold _ _ hh hht,add_zero,← ht]
  exact D.VEmbed_mem _

include hd in
theorem lower_normal (hT : 0 < T) (hx : x ∈ D.VNormal Γ) :
    ∃ t ∈ Ioo 0 T, ∃ y ∈ D.V, D.NormalReach Γ t x y := by
  obtain ⟨Y,rfl⟩ := (D.range_normalEmbed Γ ▸ hx : x ∈ range (D.normalEmbed Γ))
  have hh := half_pos hT
  have hlt := half_lt_self hT
  obtain ⟨c,u,hu,ha,hb⟩ := D.lower_solution hd Y hh hlt.le
  obtain ⟨t,ht,hct,hyt⟩ := exists_time (ha.and hb) hh.le hlt le_rfl
  exact ⟨t,⟨hh.trans ht.1,ht.2⟩,u t,hyt ht.1.le,c,u,hu.shorten ht.2.le,
    hct.mono (Icc_subset_Icc le_rfl ht.2.le),rfl⟩

include hd in
/-- The initial preparation of Section 8.2 with no restriction on the
geometry of the patch beyond the spaces used to specify the datum. -/
theorem prepare_normal (hT : 0 < T) (hx : x ∈ D.L2Gamma Γ) :
    ∃ t ∈ Ioo 0 T, ∃ y ∈ D.V, D.NormalReach Γ t x y := by
  obtain ⟨s,hs,v,hv,ha⟩ := D.reach_normal hd (half_pos hT) hx
  obtain ⟨t,ht,w,hw,hb⟩ := D.lower_normal hd (half_pos hT) hv
  exact ⟨s+t,⟨add_pos hs.1 ht.1,by linarith only [hs.2,ht.2]⟩,w,hw,
    D.normalReach_composes Γ hs.1 ht.1 ha hb⟩

end NavierStokes.Domain
