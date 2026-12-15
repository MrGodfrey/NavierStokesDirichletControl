module

public import NavierStokes.Linear.SmoothingGain
public import NavierStokes.Iteration.ScalarGain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform short-window estimates for each term of the oscillatory duality bound -/

@[expose] public section

open Real Set
noncomputable section
namespace NavierStokes.Iteration.Estimate

variable {a b : ℝ} {f g : ℝ → ℝ → ℝ}

theorem bounded_by (hg : Estimate a g)
    (he : ∀ h r : ℝ, 0 < h → h ≤ 1 → 0 < r → r < 1 → 0 ≤ f h r ∧ f h r ≤ g h r) :
    Estimate a f := by
  obtain ⟨C,hC,H⟩ := hg
  refine ⟨C,hC,fun h r hh hu hr h₁ => ?_⟩
  obtain ⟨hx,hy⟩ := he h r hh hu hr h₁
  exact ⟨hx,hy.trans (H h r hh hu hr h₁).2⟩

theorem scale_left (hf : Estimate a f) {c : ℝ} (hc : 0 ≤ c) :
    Estimate a (fun h r => c * f h r) := by
  simpa only [zero_add] using (const hc).mul hf

theorem scale_right (hf : Estimate a f) {c : ℝ} (hc : 0 ≤ c) :
    Estimate a (fun h r => f h r * c) := by
  simpa only [add_zero] using hf.mul (const hc)

theorem multiply (hf : Estimate a f) (hg : Estimate 0 g) :
    Estimate a (fun h r => f h r * g h r) := by
  simpa only [add_zero] using hf.mul hg

theorem tail_factor (X : ℝ) :
    Estimate 0 (fun h _ => 4 * exp (X^2*(h/8)/2) / √(h/8)) := by
  have H := invLength.scale_left (c := 8) (by norm_num)
  apply (H.scale_left (c := 4*exp (X^2)) (by positivity)).bounded_by
  intro h r hh hu _ _
  refine ⟨by positivity,?_⟩
  rw [div_eq_mul_inv]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg X)]
  · rw [show 8*h⁻¹ = (h/8)⁻¹ by rw [inv_div,div_eq_mul_inv]]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith

theorem jet_factor {C : ℝ} (hC : 1 ≤ C) (N : ℕ) :
    Estimate 0 (fun h _ => C * (h/8)⁻¹^N) := by
  simp_rw [inv_div,div_eq_mul_inv]
  simpa only [mul_zero] using
    ((invLength.scale_left (c := 8) (by norm_num)).pow N).scale_left (zero_le_one.trans hC)

end NavierStokes.Iteration.Estimate

namespace NavierStokes.Linear.Smoothing
open Iteration
attribute [local instance] compactCarrier

variable {n : ℕ} (Y : GainFactors) (D : Domain n) (hd : n=2 ∨ n=3) (l k : ℕ)
    {A B δ E r σ : ℝ → ℝ → ℝ} {α β γ ε ρ τ : ℝ}

theorem GainFactors.cost_estimate
    (hA : Estimate α A) (hB : Estimate β B) (hδ : Estimate γ δ) (hE : Estimate ε E)
    (hr : Estimate ρ r) (hσ : Estimate τ σ)
    {z : ℝ}
    (h₁ : z ≤ (↑(2*k : ℕ) : ℝ) * γ + α)
    (h₂ : z ≤ 2*γ + (β+β))
    (h₃ : z ≤ β+ε) (h₄ : z ≤ ε+ε) (h₅ : z ≤ ρ+τ) :
    Estimate z (fun h x => Y.cost D hd l k h (δ h x) (A h x) (B h x) (E h x)
      (r h x) (σ h x)) := by
  have hJ := Estimate.jet_factor Y.hC Y.N
  have hG := Estimate.jet_factor Y.hR Y.M
  have ha := hA.scale_left (norm_nonneg (spaceMap D 2))
  have hb := hB.scale_left (norm_nonneg (spaceMap D 4))
  have hP := (((hδ.pow (2*k)).scale_left (c := 2*(l:ℝ)) (by positivity)).mul
    ((ha.scale_left (c := 2^(k+1)) (by positivity)).multiply hJ)).weaken h₁
  have hx := (((((hb.scale_left (c := 2^1) (by positivity)).mul hb).scale_left
    (c := (n:ℝ)) (by positivity)).scale_left (c := 2^1) (by positivity)).multiply hJ)
  have hy := ((hδ.pow 2).scale_left (c := (l:ℝ)^2) (by positivity)).mul hx
  norm_num only [Nat.cast_ofNat] at hy
  have hQ := hy.weaken h₂
  have ht := (((hB.scale_left (norm_nonneg (spaceMap D 2))).scale_left
    (c := (l:ℝ)) (by positivity)).scale_left (c := 2) (by positivity))
  have hm := (ht.weaken (min_le_left β ε)).add
    (hE.weaken (min_le_right _ _))
  have he := (((hG.scale_left (c := (n:ℝ)) (by positivity)).mul hm).mul hE).weaken
    (b := z) (by rw [zero_add,← min_add_add_right]; exact le_min h₃ h₄)
  have hL := ((hE.pow 2).scale_left (tri_nonneg D hd)).scale_right
    (c := 1+exp (Y.backward^2)) (by positivity)
  have hh := hL.weaken (b := z) (by norm_num; linarith)
  have hsum := (((hP.add hQ).add he).add hh).add ((hr.mul hσ).weaken h₅)
  have h := (Estimate.tail_factor Y.forward).mul hsum
  rw [zero_add] at h
  refine h.congr ?_
  intro t x _ _ _ _
  unfold cost early waveCost lateCost
  rw [div_mul_eq_mul_div,pow_one]

open Mode

def gap (B δ L : ℝ) := L * (B^2 + B * √δ)

theorem GainFactors.planar (m N : ℕ) {c : ℝ} (hc : 0 < c) (M J : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Estimate (1 + plane.p m N) (fun h r =>
      let B := plane.amp m N c M h r
      let δ := plane.delta m r
      Y.cost D hd l (plane.count m) h δ B B (gap B δ L * h⁻¹)
        (exp (J * (h⁻¹)^4) * r) (plane.sigma m N c h r)) := by
  have hb := plane.amp_est m N hc M
  have hδ : Estimate (plane.alpha m) (fun _ r => plane.delta m r) :=
    Estimate.power _
  have h₂ : plane.alpha m / 2 ≤ plane.base m N := by
    linarith only [plane.alpha_le m,plane.base_gt m N,plane.threshold_ge]
  have hg := (((hb.pow 2).weaken (b := plane.base m N + plane.alpha m / 2)
    (by norm_num; linarith only [h₂])).add (hb.mul hδ.sqrt)).scale_left hL
  have hq := plane.quadratic m N
  rw [show plane.layer = 1/2 by simp [Mode.layer]] at hq
  apply Y.cost_estimate D hd l (plane.count m) hb hb hδ (hg.multiply Estimate.invLength) (Estimate.radius.mul_coeff J)
    (plane.sigma_est m N hc)
  · push_cast
    linarith only [plane.oscillatory m N]
  · linarith only [hq,plane.alpha_pos m]
  · linarith only [hq]
  · linarith only [hq,plane.alpha_pos m]
  · exact add_le_add_right (plane.p_le_q m N) _

end NavierStokes.Linear.Smoothing
