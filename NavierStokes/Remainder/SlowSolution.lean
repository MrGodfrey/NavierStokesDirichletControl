module

public import NavierStokes.Remainder.SlowData
public import NavierStokes.Strong.Restart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Existence and terminal estimates for the slow correction (§3.3 Step 2) -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.ApproxSlow

open Strong Remainder

variable {d : ℕ} [NeZero d] {D : Domain d}

theorem solution_for {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    {L : ℝ} (hL : 0 ≤ L) :
      ∃ C : ℝ, 0 < C ∧ ∀ {B ω₀ : Set (Point d)} {ε κ : ℝ} {w₀ w : Point d → Point d}
        {S : D.ApproxSlow B ω₀ ε κ L w₀ w} (P : S.Data),
        0 < ε → ε ≤ 1 → C * ε < 1 →
        ∃ v r g, Evolution (V := D.VGraph) (H := D.Velocity)
          D.VEmbed N (P.G.forward D) 0 ε 0 P.forcing v r g ∧
          ∀ t ∈ Icc 0 ε, ‖v t‖^2 ≤ C * ε ∧ ‖D.VEmbed (v t)‖^2 ≤ C * ε^2 := by
  obtain ⟨C,hC,h⟩ := slow_existence (V := D.VGraph) (H := D.Velocity) (i := D.massInclusion) (N := N)
    D.massInclusion_compact D.massInclusion_injective hn
    (constant d L)
  refine ⟨C,hC,?_⟩
  intro B ω₀ ε κ w₀ w S P he he' hs
  obtain ⟨v,r,g,hv,hb⟩ := h (ε := ε) (B := P.G.forward D) (f := P.forcing) he hs (P.bounds hL he he')
    (P.G.forward_smooth D).continuous.continuousOn
    (P.forcing_mem 0 ε)
  refine ⟨v,r,g,hv,fun t ht => ?_⟩
  have hh := hb t ht
  refine ⟨(le_add_of_nonneg_right (show 0 ≤ ε⁻¹ * ‖D.VEmbed (v t)‖^2 by positivity)).trans hh,?_⟩
  have hm := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sq_nonneg ‖v t‖)).trans hh) he.le
  rw [← mul_assoc,mul_inv_cancel₀ he.ne',one_mul] at hm
  exact hm.trans_eq (by ring)

set_option maxHeartbeats 500000 in
theorem solution (D : Domain d) (hd : d = 2 ∨ d = 3) {L : ℝ} (hL : 0 ≤ L) :
    ∃ N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity,
      Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N ∧ Realizes D hd N ∧ Advects D N ∧
      ∃ C : ℝ, 0 < C ∧ ∀ {B ω₀ : Set (Point d)} {ε κ : ℝ} {w₀ w : Point d → Point d}
        {S : D.ApproxSlow B ω₀ ε κ L w₀ w} (P : S.Data),
        0 < ε → ε ≤ 1 → C * ε < 1 →
        ∃ v r g, Evolution (V := D.VGraph) (H := D.Velocity)
          D.VEmbed N (P.G.forward D) 0 ε 0 P.forcing v r g ∧
          ∀ t ∈ Icc 0 ε, ‖v t‖^2 ≤ C * ε ∧ ‖D.VEmbed (v t)‖^2 ≤ C * ε^2 := by
  obtain ⟨N,hn,hr,ha⟩ := (stokesH2 D).physical_exists hd
  exact ⟨N,hn,hr,ha,solution_for hn hL⟩

end NavierStokes.Domain.ApproxSlow
