module

public import NavierStokes.BoundaryDirection.LinearDecomposed
public import NavierStokes.BoundaryLocal.BodyJet
public import NavierStokes.NormalWave.Symbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong estimates of smooth wall extensions

Two mixed derivatives suffice for the strong state estimate on intervals of length at most one.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

def bodyRate (D : Domain d) (A : Background d) : D.Path :=
  bodySlice D (timePartial_smooth A.smooth).continuous

theorem body_value (D : Domain d) (A : Background d) :
    D.H1Embed ∘ bodyJet D A = bodySlice D A.smooth.continuous :=
  funext (bodyJet_fst D A)

theorem body_off (D : Domain d) {A : Background d} (h : ∀ x, A.field (t,x) = 0) :
    bodyJet D A t = 0 := by
  apply D.H1Embed_injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [(bodyJet_rep D A t).2.1,Lp.coeFn_zero (Point d) 2 D.bulk] with x hx hx'
  exact hx.trans ((h x).trans hx'.symm)

def bodyCost (D : Domain d) :=
  (‖D.vectorSobolevJet 0‖ + ‖D.vectorSobolevEmbed 0‖ + 1) * ‖D.scalarOne‖

theorem bodyCost_nonneg (D : Domain d) : 0 ≤ bodyCost D := by
  unfold bodyCost
  positivity

theorem body_state (D : Domain d) (A : Background d)
    (hab : a ≤ b) (hlen : b-a ≤ 1) (hR : 0 ≤ R)
    (h : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, JetBound 2 A.field (t,x) R) :
    StrongState D a b (bodyJet D A) (bodyRate D A) (bodyCost D * R) := by
  have hh : 0 ≤ bodyCost D * R := mul_nonneg (bodyCost_nonneg D) hR
  have hl (s : ℝ) (hs : s ≤ ‖D.vectorSobolevJet 0‖ + ‖D.vectorSobolevEmbed 0‖ + 1) :
      s * (R * ‖D.scalarOne‖) ≤ bodyCost D * R := by
    unfold bodyCost
    rw [mul_right_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hR) (norm_nonneg _)
  refine ⟨Remainder.bodyJet_continuous D A |>.continuousOn,?_,?_,?_,?_,
    bodySobolev D A.smooth 2,?_,ae_of_all _ (fun t =>
      (bodySobolev_apply D A.smooth 2 t).trans (bodyJet_fst D A t).symm)⟩
  · intro t ht
    apply ((D.vectorSobolevJet 0).le_opNorm (bodySobolev D A.smooth 1 t)).trans
    exact (mul_le_mul_of_nonneg_left (bodySobolev_bound D A.smooth (j:=0) (k:=1)
      hR (fun x hx => (h t ht x hx).lower (by decide))).base (norm_nonneg (D.vectorSobolevJet 0))).trans
      (hl _ (by linarith [norm_nonneg (D.vectorSobolevEmbed 0)]))
  · rw [body_value]
    exact ((body_force_smooth D A.smooth).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  · rw [body_value]
    exact ae_of_all _ (Remainder.body_derivative D A)
  · apply TimeBound.of_continuous hab hlen hh
      (bodySlice_continuous D (timePartial_smooth A.smooth).continuous).continuousOn
    intro t ht
    exact (body_time_bound D (timePartial_smooth A.smooth) (j:=0) hR (fun x hx =>
      ((h t ht x hx).lower (by decide : 0+1 ≤ 2)).timePartial A.smooth)).base.trans
      (hl _ (by linarith [norm_nonneg (D.vectorSobolevJet 0)]))
  apply TimeBound.of_continuous hab hlen hh (bodySobolev_smooth D A.smooth 2).continuous.continuousOn
  intro t ht
  have h₂ := (bodySobolev_bound D A.smooth (j:=0) (k:=2) hR (h t ht)).base
  refine h₂.trans ?_
  simpa only [one_mul] using hl 1 (by linarith [norm_nonneg (D.vectorSobolevJet 0),norm_nonneg (D.vectorSobolevEmbed 0)])

end NavierStokes.BoundaryDirection
