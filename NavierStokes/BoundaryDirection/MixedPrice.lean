module

public import NavierStokes.BoundaryDirection.MixedCorrection

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}


open Real
variable {B δ P J : ℝ}

theorem trial_constants {W Y H : ℝ} (hw : 0 ≤ W) (hy : 1 ≤ Y) (hh : 0 ≤ H)
    (hj : 1 ≤ J) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ {B δ S : ℝ}, 0 ≤ B → δ ∈ Ioc 0 1 → B ≤ δ^2*√δ →
      0 ≤ S → S ≤ B^2 →
      S + W*(B*(√δ)⁻¹*δ⁻¹^2) ≤ P*B/(δ^2*√δ) ∧
      Y*S+J*B/√δ ≤ P*B/√δ ∧ H*S^2+J*B ≤ P*B ∧ H*S^2+J*B*δ ≤ P*B*δ ∧
      H*S^2+J*B^2*√δ ≤ P*B^2*√δ := by
  let P := 1+W+Y+H+J
  have hp : 1 ≤ P := by unfold P;linarith
  refine ⟨P,hp,?_⟩
  intro B δ S hb hd hB hs0 hs
  have h0 := hd.1
  have hq := sqrt_pos_of_pos h0
  have h1 := sqrt_le_one.mpr hd.2
  have hu : δ^2*√δ ≤ δ := (mul_le_of_le_one_right (sq_nonneg _) h1).trans
    (pow_le_of_le_one h0.le hd.2 (by decide))
  have hd' := hB.trans hu
  have hb' := hd'.trans hd.2
  have hs' : B^2 ≤ B := pow_le_of_le_one hb hb' (by decide)
  have hss := hs.trans hs'
  have hj' : S^2 ≤ S := pow_le_of_le_one hs0 (hss.trans hb') (by decide)
  have hsp : S^2 ≤ B*δ := (hj'.trans hs).trans (by rw [sq];gcongr)
  have hsq : S^2 ≤ B^2*√δ := (pow_le_pow_left₀ hs0 hs 2).trans
    (by rw [sq (B^2)];exact mul_le_mul_of_nonneg_left (hs'.trans (hd'.trans
      ((Real.le_sqrt h0.le h0.le).mpr (pow_le_of_le_one h0.le hd.2 (by decide))))) (sq_nonneg _))
  have aux (r : ℝ) (hr : 0 ≤ r) (h : S^2 ≤ r) : H*S^2+J*r ≤ P*r := by
    rw [show P*r = (1+W+Y)*r+(H*r+J*r) by unfold P;ring]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left h hh) _).trans
      (le_add_of_nonneg_left (by positivity))
  refine ⟨?_,?_,aux B hb (hj'.trans hss),?_,?_⟩
  · rw [show W*(B*(√δ)⁻¹*δ⁻¹^2) = W*(B/(δ^2*√δ)) by ring,
      show P*B/(δ^2*√δ) = P*(B/(δ^2*√δ)) by ring]
    have h := hss.trans (le_div_self hb (show 0 < δ^2*√δ by positivity) (hu.trans hd.2))
    refine (add_le_add_left h _).trans ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold P;linarith) (by positivity)
  · have h : S ≤ B/√δ := hss.trans (le_div_self hb hq h1)
    rw [mul_div_assoc,mul_div_assoc]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left h (show 0 ≤ Y by positivity)) _).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold P;linarith) (by positivity)
  · simpa only [mul_assoc] using aux (B*δ) (by positivity) hsp
  · simpa only [mul_assoc] using aux (B^2*√δ) (by positivity) hsq

end NavierStokes.Linear.Boundary
