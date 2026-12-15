module

public import NavierStokes.Harmonic.PlanarControl
public import NavierStokes.Linear.SmoothingPrepared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Planar physical estimate on the full short interval

One cutoff time works simultaneously for all four velocity modes and
the whole scalar force. The constants can be chosen on a fixed larger
time interval independently of the starting point, length and amplitude. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

variable {D : Domain 2} {G : Background 2} {a b t s h B δ K M C : ℝ}
    {S : Set (Point 2)} {k : ℕ} {f : Fin 2 → Smooth (SpaceTime 2)} {p : Smooth (SpaceTime 2)}
    {W : Fin 4 → Wave D (Ioo a (a+3*h/4)) S 0}

def totalCost (D : Domain 2) (M C : ℝ) :=
  tailCost M * (quadCost M*(1+multiplier D 0)^2 + factor M*baseCost D + 4*cost M*C)

theorem total_nonneg (D : Domain 2) (hm : 0 ≤ M) (hc : 0 ≤ C) :
    0 ≤ totalCost D M C := by
  have ht := zero_le_one.trans (tail_ge M)
  have hq := quad_pos M
  have hf := factor_pos M
  have hb := zero_le_one.trans (baseCost_ge D)
  have hw := cost_nonneg hm
  unfold totalCost
  positivity

private theorem total_bound {m : ℝ} (D : Domain 2) (hm : 0 ≤ M) (hc : 0 ≤ C)
    (hB : 0 ≤ B) (hx : m^2 ≤ (1+multiplier D 0)^2 * (B*√δ)) :
    tailCost M * (quadCost M * m^2 +
      (factor M*(baseCost D*B^2) + 4*(cost M*(C*B*√δ)))) ≤ gap B δ (totalCost D M C) := by
  have ht := zero_le_one.trans (tail_ge M)
  have hq := quad_pos M
  have hf := factor_pos M
  have hb := zero_le_one.trans (baseCost_ge D)
  have hw := cost_nonneg hm
  unfold gap totalCost
  rw [mul_assoc (tailCost M)]
  apply mul_le_mul_of_nonneg_left _ ht
  linarith only [mul_le_mul_of_nonneg_left hx hq.le,
    show 0 ≤ quadCost M*(1+multiplier D 0)^2*B^2 by positivity,
    show 0 ≤ factor M*baseCost D*(B*√δ) by positivity,
    show 0 ≤ 4*cost M*C*B^2 by positivity]

theorem planar_gap (D : Domain 2) (G : Background 2) (S : Set (Point 2)) (s t : ℝ) :
    StrongGap D G S s t := by
  obtain ⟨M,hM⟩ := Drift.exists_bound (V := D.VGraph) (H := D.Velocity)
    ((G.forward_smooth D).of_le (by simp)) s t
  obtain ⟨C,hC,hc⟩ := wave_law D
  have hm := zero_lt_one.trans_le hM.one
  refine ⟨3,totalCost D M C, 1/4/M,total_nonneg D hm.le hC,by positivity,?_⟩
  intro a h B δ ha ht hh hB hd hδ h₀ W f p hw x w e P hx hf _ hp hg
  have st := setting_of_drift hM ha ht hh
  have he := planar_close hc hw hB.1 hd ((le_div_iff₀ hm).mp hδ) st hx
  have hz := Strong.switch_off D hf (s := a+2*h/3) (b := a+h)
    (fun τ hτ z _ => hw.off δ τ hτ.1.le z)
  exact nonlinear hh st he hp hg hz (modes_off hw)
    (total_bound D hm.le hC hB.1 (size_bound hw hh hB hd h₀ hx))

end NavierStokes.Harmonic
