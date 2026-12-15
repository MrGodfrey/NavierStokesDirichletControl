module

public import NavierStokes.Three.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three-dimensional one-step costs. All constants are fixed before selecting
the small amplitude, the smoothing scale and the two time frequencies. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Iteration Iteration.Mode
attribute [local instance] Smoothing.compactCarrier

structure Factors extends GainFactors where
  wall : ℝ
  order : ℕ
  positive : 1 ≤ wall

namespace Factors

variable (Y : Factors) (D : Domain 3) (m k : ℕ)

def error (L B δ h : ℝ) := L*B*δ*√δ*h⁻¹

def early (C L h δ B : ℝ) :=
  let J := Y.C * (h/8)⁻¹^Y.N
  let E := error L B δ h
  waveCost 3 m k δ (‖spaceMap D 2‖*(4*C*B*δ⁻¹^2)) (‖spaceMap D 4‖*(C*B)) J +
    ‖spaceMap D 2‖*(3*(B^2*δ^2))*J + Y.wall*(h/8)⁻¹^Y.order*(B^2*δ^2) +
    3 * (Y.R*(h/8)⁻¹^Y.M) * (2*(vol D 2 * (m*(C*B) + L*B))+E) * E

def cost (C L h δ B r σ : ℝ) :=
  4 * exp (Y.forward^2*(h/8)/2) *
    (Y.early D m k C L h δ B + lateCost D dim3 Y.backward (error L B δ h) + r*σ) / √(h/8)

theorem vol_nonneg : 0 ≤ vol D 2 := by unfold vol; positivity

theorem early_nonneg {C L h : ℝ} (hc : 1 ≤ C) (hl : 0 ≤ L)
    (hh : 0 < h) (hd : 0 < δ) (hb : 0 ≤ B) : 0 ≤ Y.early D m k C L h δ B := by
  have h₁ := Y.hC
  have h₂ := Y.hR
  have h₃ := Y.positive
  have h₄ := vol_nonneg D
  unfold early error waveCost
  dsimp only
  positivity

theorem estimate (l N : ℕ) {c C L : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (K J : ℝ) :
    Estimate (1 + spatial.p l N) (fun h r =>
      Y.cost D m (spatial.count l+1) C L h (spatial.delta l r)
        (spatial.amp l N c K h r) (exp (J*(h⁻¹)^4)*r) (spatial.sigma l N c h r)) := by
  let k := spatial.count l+1
  let z := 1 + spatial.p l N
  have hB := spatial.amp_est l N hc K
  have hδ : Estimate (spatial.alpha l) (fun _ r => spatial.delta l r) := Estimate.power _
  have hi := (spatial.delta_est l (-2)).congr
    (g := fun _ r => (spatial.delta l r)⁻¹^2) (by
      intro h r _ _ hr _
      rw [Real.rpow_neg (by unfold delta; positivity),Real.rpow_two,inv_pow])
  have hJ := Estimate.jet_factor Y.hC Y.N
  have hG := Estimate.jet_factor Y.hR Y.M
  have hW := Estimate.jet_factor Y.positive Y.order
  have hA := (((hB.scale_left (c := 4*C) (by positivity)).mul hi).scale_left
    (norm_nonneg (spaceMap D 2)))
  have hb := (hB.scale_left (zero_le_one.trans hC)).scale_left (norm_nonneg (spaceMap D 4))
  have hP := (((hδ.pow (2*k)).scale_left (c := 2*(m:ℝ)) (by positivity)).mul
    ((hA.scale_left (c := 2^(k+1)) (by positivity)).multiply hJ)).weaken (b := z) (by
      unfold z k; push_cast; linarith only [spatial.oscillatory l N])
  have hx := ((((hb.scale_left (c := 2^1) (by positivity)).mul hb).scale_left
    (c := ((3:ℕ):ℝ)) (by positivity)).scale_left (c := 2^1) (by positivity)).multiply hJ
  have hq := spatial.quadratic l N
  rw [show spatial.layer = 3/2 by simp [Mode.layer]] at hq
  have ha := spatial.alpha_pos l
  have hQ := (((hδ.pow 2).scale_left (c := (m:ℝ)^2) (by positivity)).mul hx).weaken (b := z)
    (by unfold z; norm_num; linarith only [hq,ha])
  have hd := ((hB.pow 2).mul (hδ.pow 2)).weaken (b := z)
    (by unfold z; norm_num; linarith only [hq,ha])
  have hr := ((hd.scale_left (c := 3) (by norm_num)).scale_left
    (norm_nonneg (spaceMap D 2))).multiply hJ
  have hw := hW.mul hd
  rw [zero_add] at hw
  have hE := ((((hB.scale_left hL).mul hδ).mul hδ.sqrt).multiply Estimate.invLength)
  have ht := ((((hB.scale_left (zero_le_one.trans hC)).scale_left (Nat.cast_nonneg m)).add
    (hB.scale_left hL)).scale_left (vol_nonneg D)).scale_left (c := 2) (by norm_num)
  have hV := ht.add (hE.weaken (by linarith only [ha]))
  have he := (((hG.scale_left (c := 3) (by norm_num)).mul hV).mul hE).weaken
    (b := z) (by unfold z; linarith only [hq])
  have hL' := ((hE.pow 2).scale_left (tri_nonneg D dim3)).scale_right
    (c := 1+exp (Y.backward^2)) (by positivity)
  have hh := hL'.weaken (b := z) (by unfold z; norm_num; linarith only [hq,ha])
  have hs := ((Estimate.radius.mul_coeff J).mul (spatial.sigma_est l N hc)).weaken
    (b := z) (by simp [z,Mode.p])
  have hsum := ((((((hP.add hQ).add hr).add hw).add he).add hh).add hs)
  have H := (Estimate.tail_factor Y.forward).mul hsum
  rw [zero_add] at H
  refine H.congr ?_
  intro h r _ _ _ _
  unfold cost early waveCost lateCost error
  rw [div_mul_eq_mul_div,pow_one]

end Factors

end NavierStokes.Three
