module

public import NavierStokes.Strong.Convection
public import NavierStokes.Strong.Time
import Mathlib.Tactic.Linarith

/-! # Positive-time regular intervals in the physical graph norm -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff

variable {n : ℕ} {D : Domain n}

variable {a b s t : ℝ} {u : D.Path}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

structure Regular (D : Domain n) (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity)
    (u : D.Path) (a b : ℝ) (w : ℝ → D.VGraph) : Prop where
  strong : ∃ d g, Solution D.VEmbed N a b (w a) 0 w d g
  matches_path : EqOn u (fun r => D.VEmbed (w r)) (Icc a b)
  smooth : ContDiffOn ℝ ∞ w (Ioo a b)

theorem regular_interval (hd : n = 2 ∨ n = 3)
    (hr : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (hn : Realizes D hd N)
    (hu : D.Free u a b) (ha : a ≤ s) (hst : s < t) (hb : t ≤ b) :
    ∃ r q : ℝ, s < r ∧ r < q ∧ q < t ∧ D.Free u r b ∧
      ∃ w : ℝ → D.VGraph, Regular D N u r q w := by
  obtain ⟨r,hr',hv,_,hF⟩ := hu.restart ha hst hb
  rw [← D.range_VEmbed] at hv
  obtain ⟨x,hx⟩ := hv
  obtain ⟨T,hT,ht⟩ := hr.local_solver D.VEmbed_isCompactOperator D.VEmbed_injective (norm_nonneg x)
  obtain ⟨q,hrq,hq⟩ := exists_between (lt_min hr'.2 (lt_add_of_pos_right r hT))
  have hqt := lt_of_lt_of_le hq (min_le_left _ _)
  have hlen : q-r < T := by linarith only [lt_of_lt_of_le hq (min_le_right _ _)]
  obtain ⟨R,⟨S⟩⟩ := ht hrq.le hlen
  have hsol := S.free_solution (le_refl ‖x‖)
  have hfree := hF b (right_mem_Icc.mpr (hr'.2.le.trans hb))
  refine ⟨r,q,hr'.1,hrq,hqt,hfree,S.velocity (x,0),⟨?_,?_,?_⟩⟩
  · rw [hsol.initial]
    exact ⟨_,_,hsol⟩
  · exact hsol.eq_free hn (hF q ⟨hrq.le,hqt.le.trans hb⟩) hx
  · refine S.time_smooth D.VEmbed_injective le_rfl (hqt.trans_le hb) (u := u) ?_
    intro y hy w d g he
    exact he.eq_free hn (Domain.LerayHopf.shorten hfree hy.le) hx

theorem StokesH2.regular (h : StokesH2 D) (hd : n = 2 ∨ n = 3)
    (hu : D.Free u a b) (ha : a ≤ s) (hst : s < t) (hb : t ≤ b) :
    ∃ (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity),
      Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N ∧ Advects D N ∧
      ∃ r q : ℝ, s < r ∧ r < q ∧ q < t ∧ D.Free u r b ∧
        ∃ w : ℝ → D.VGraph, Regular D N u r q w := by
  obtain ⟨N,hr,hn,hN⟩ := h.physical_exists hd
  exact ⟨N,hr,hN,regular_interval hd hr hn hu ha hst hb⟩

end NavierStokes.Strong
