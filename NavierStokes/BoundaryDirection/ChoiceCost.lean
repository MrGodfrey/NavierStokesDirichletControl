module

public import NavierStokes.Iteration.ScalarGain
public import NavierStokes.Linear.SmoothingExponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Power budget for the normal boundary step

The amplitude is enlarged by a fixed coefficient A. The loss combines
the two spatial derivatives of the fast field and the control jets. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}
open Iteration Real
open Iteration.Mode (normal)

variable {m n j N : ℕ} {r c δ₀ A B C W ε σ : ℝ}

theorem wall_amp (m N : ℕ) (c W h r : ℝ) :
    normal.amp m N c W h r =
      √r * (exp (W*(h^4)⁻¹) * (normal.sigma m N c h r)⁻¹^N) := by
  simp only [Iteration.Mode.amp,reduceCtorEq,ite_false,inv_pow]
  ring

theorem wall_loss (m : ℕ) (hδ : 0 < δ) :
    δ ^ (-normal.loss m) = (√δ)⁻¹ * δ⁻¹^(2*m+2) := by
  rw [Real.rpow_neg hδ.le,inv_pow,← mul_inv,Real.sqrt_eq_rpow,← Real.rpow_natCast,
    ← Real.rpow_add hδ]
  congr 2
  simp only [Iteration.Mode.loss,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem wall_control (m N : ℕ) (hc : 0 < c) (W : ℝ) (hA : 0 ≤ A)
    (hC : 0 ≤ C) :
    Estimate (1/8) (fun h r =>
      let δ := normal.delta m r
      C * (A * normal.amp m N c W h r * (√δ)⁻¹ * δ⁻¹^(2*m+2))) := by
  have h := ((normal.control m N hc W m le_rfl).scale_left hA).scale_left hC
  refine (h.weaken normal.threshold_ge).congr ?_
  intro h r _ _ hr _
  rw [wall_loss m (δ := normal.delta m r) (Real.rpow_pos_of_pos hr _)]
  ring

theorem wall_endpoint (m N n : ℕ) (hc : 0 < c) (W : ℝ) (hA : 0 ≤ A)
    (hC : 0 ≤ C) :
    Estimate (1+normal.p m N) (fun h r =>
      let δ := normal.delta m r
      let σ := normal.sigma m N c h r
      let B := A * normal.amp m N c W h r
      C * h⁻¹^n * (exp (W*(h^4)⁻¹)*r*√σ + B*δ^(2*normal.count m) + B^2*√δ)) := by
  have h₁ := (normal.smoothing_error m N hc).mul_coeff W
  have h₂ := (normal.linear_error m N hc W).scale_left hA
  have h₃ := (normal.layer_error m N hc W).scale_left (sq_nonneg A)
  have h₀ := (Estimate.invLength.pow n).scale_left hC
  rw [mul_zero] at h₀
  refine (((h₁.add h₂).add h₃).multiply h₀).congr ?_
  intro h r _ _ _ _
  simp only [Iteration.Mode.layer,reduceCtorEq,ite_true,ite_false,Real.sqrt_eq_rpow,inv_pow]
  ring


theorem wall_contract {B : ℝ} (hδ : δ ∈ Ioc 0 1) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (he : A * (B * δ ^ (-normal.loss 0)) ≤ min ε 1) :
    B ≤ 1 ∧ A*B ≤ ε * (δ^2 * √δ) := by
  have hz := hδ.1
  rw [wall_loss 0 hz] at he
  norm_num only [Nat.mul_zero,zero_add,inv_pow] at he
  rw [← mul_inv,mul_comm (√δ),← mul_assoc,← div_eq_mul_inv] at he
  have h' := (div_le_iff₀ (by positivity : 0 < δ^2*√δ)).mp he
  have hu : δ^2 * √δ ≤ 1 := (mul_le_of_le_one_right (sq_nonneg _) (sqrt_le_one.mpr hδ.2)).trans
    (pow_le_one₀ hz.le hδ.2)
  exact ⟨((le_mul_of_one_le_left hB hA).trans h').trans
    ((mul_le_of_le_one_left (by positivity) (min_le_right ..)).trans hu),
    h'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))⟩

theorem wall_budget (m N n : ℕ) (hc : c ∈ Ioc 0 (1/12)) (W : ℝ) (hA : 1 ≤ A)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ h r : ℝ, h ∈ Ioc 0 1 → r ∈ Ioo 0 1 → gain X h r (1/8) ≤ 1 →
      let δ := normal.delta m r
      let σ := normal.sigma m N c h r
      let B := normal.amp m N c W h r
      δ ∈ Ioc 0 1 ∧ σ ∈ Ioc 0 (c*h) ∧ σ ≤ h/12 ∧ B ∈ Ioc 0 1 ∧
      A*B ≤ ε*(δ^2*√δ) ∧
      C*(A*B*(√δ)⁻¹*δ⁻¹^(2*m+2)) ≤ gain X h r (1/8) ∧
      C*h⁻¹^n*(exp (W*(h^4)⁻¹)*r*√σ + A*B*δ^(2*normal.count m) + (A*B)^2*√δ) ≤
        gain X h r (1+normal.p m N) := by
  have ha := zero_le_one.trans hA
  obtain ⟨X,hX,hx⟩ := ((normal.control m N hc.1 W 0 (normal.loss_mono m)).scale_left ha).small
    (lt_of_lt_of_le (by norm_num) normal.threshold_ge)
    (lt_min hε zero_lt_one)
  obtain ⟨Y,_,hy⟩ := (wall_control m N hc.1 W ha hC).uniform
  obtain ⟨Z,_,hz⟩ := (wall_endpoint m N n hc.1 W ha hC).uniform
  let Q := max X (max Y Z)
  refine ⟨Q,hX.trans (le_max_left ..),?_⟩
  intro h r hh hr hg δ σ B
  obtain ⟨hδ,hδ',hσ,hσ'⟩ := normal.admissible m N hc.1 hh.1 hr.1 hr.2
  have hd : δ ∈ Ioc 0 1 := ⟨hδ,hδ'.le⟩
  have hB : 0 < B := by
    unfold B
    rw [wall_amp]
    have := hr.1
    positivity
  obtain ⟨hb,hq⟩ := wall_contract hd hA hB.le (hx Q (le_max_left ..) h r hh.1 hh.2 hr.1 hr.2 hg)
  refine ⟨hd,⟨hσ,hσ'.le⟩,?_,⟨hB,hb⟩,hq,
    hy Q (by unfold Q;simp) h r hh.1 hh.2 hr.1 hr.2,
    hz Q (by unfold Q;simp) h r hh.1 hh.2 hr.1 hr.2⟩
  exact hσ'.le.trans (by linarith only [mul_le_mul_of_nonneg_right hc.2 hh.1.le])


end NavierStokes.Linear.Boundary
