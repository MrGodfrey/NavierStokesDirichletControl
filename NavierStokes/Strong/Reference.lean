module

public import NavierStokes.Strong.Stability
public import NavierStokes.Energy.Uniqueness
import Mathlib.Tactic.Linarith

/-! # Strong reference intervals for a prescribed Leray–Hopf trajectory -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}

/-- Only the solenoidal action of the convection representative is prescribed. -/
def Realizes (D : Domain n) (hd : n = 2 ∨ n = 3)
    (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity) : Prop :=
  ∀ u g z, ⟪D.VEmbed z,N u g⟫ =
    D.trilinear hd u (ContinuousLinearMap.adjoint (𝕜 := ℝ) D.VEmbed g) z

set_option maxHeartbeats 500000 in
theorem Solution.test (h : Solution D.VEmbed N a b x f w d g) (hn : Realizes D hd N) :
    ∀ᵐ t ∂timeMeasure a b, ∀ z : D.VGraph, ⟪D.VEmbed z,d t⟫ +
      ⟪z.val.snd,(w t).val.snd⟫ + D.trilinear hd (w t) (w t) z = ⟪D.VEmbed z,f t⟫ := by
  filter_upwards [h.equation,h.adjoint] with t ht he z
  have hh := congrArg (fun y => ⟪D.VEmbed z, y⟫) ht
  have hg : ⟪D.VEmbed z,g t⟫ = ⟪z,w t⟫ := by
    rw [← he, ContinuousLinearMap.adjoint_inner_right]
  rw [inner_add_right,inner_sub_right,inner_add_right,hn,he] at hh
  linarith only [hh,hg,D.VGraph_inner z (w t)]

theorem Solution.eq_free {u : D.Path} (h : Solution D.VEmbed N a b x 0 w d g)
    (hn : Realizes D hd N) (hu : D.Free u a b) (hx : D.VEmbed x = u a) :
    EqOn u (fun t => D.VEmbed (w t)) (Icc a b) := by
  refine Domain.LerayHopf.eq_strong hd hu h.continuous (h.initial ▸ hx) h.rate ?_ ?_
  · intro t ht
    rw [h.initial]
    exact h.primitive t ht
  · simpa only [Pi.zero_apply,inner_zero_right] using h.test hn

/-- Conditional only on the spatial convection estimate. Both endpoints
belong to the interval of agreement and the original continuation is retained. -/
theorem reference_interval {u : D.Path} (h : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (hn : Realizes D hd N)
    (hu : D.Free u a b) {s t : ℝ} (ha : a ≤ s) (hst : s < t) (hb : t ≤ b) :
    ∃ r q : ℝ, s < r ∧ r < q ∧ q < t ∧ D.Free u r b ∧
      ∃ (x : D.VGraph) (w : ℝ → D.VGraph) (d g : ℝ → D.Velocity),
        Solution D.VEmbed N r q x 0 w d g ∧ EqOn u (fun y => D.VEmbed (w y)) (Icc r q) ∧
        ContinuousOn u (Icc r q) := by
  obtain ⟨r,hr,hv,_,hF⟩ := hu.restart ha hst hb
  rw [← D.range_VEmbed] at hv
  obtain ⟨x,hx⟩ := hv
  obtain ⟨T,hT,ht⟩ := h.exists_solution D.VEmbed_isCompactOperator D.VEmbed_injective (norm_nonneg x)
  obtain ⟨q,hrq,hq⟩ := exists_between (lt_min hr.2 (lt_add_of_pos_right r hT))
  have hqt := lt_of_lt_of_le hq (min_le_left _ _)
  have hlen : q-r < T := by linarith only [lt_of_lt_of_le hq (min_le_right _ _)]
  obtain ⟨w,d,g,hs,_⟩ := ht hrq.le hlen x (show MemLp (0 : ℝ → D.Velocity) 2 (timeMeasure r q) from MemLp.zero) le_rfl
    (by rw [MemLp.toLp_zero,norm_zero]; exact norm_nonneg _)
  have he := hs.eq_free hn (hF q ⟨hrq.le,hqt.le.trans hb⟩) hx
  exact ⟨r,q,hr.1,hrq,hqt,hF b (right_mem_Icc.mpr (hr.2.le.trans hb)),x,w,d,g,hs,he,
    (D.VEmbed.continuous.comp_continuousOn hs.continuous).congr he⟩

end NavierStokes.Strong
