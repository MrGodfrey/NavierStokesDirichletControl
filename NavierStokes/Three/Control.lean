module

public import NavierStokes.Three.Bands
public import NavierStokes.Three.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common bound on the differentiated scalar field and its body-force norm. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

open Strong Pressure
abbrev loss (m : ℕ) := 9*(m+2)

def jetPrice (q m : ℕ) (A C : ℝ) :=
  1 + 4*q*2^(m+2)*A^(m+2)*C

def price (D : Domain 3) (q m : ℕ) (A C : ℝ) :=
  4 * jetPrice q m A C * (1 + √(D.bulk.real univ))

variable {C : ℝ} {m q : ℕ}

theorem price_large (hA : 1 ≤ A) (hC : 1 ≤ C) :
    1 ≤ price D q m A C := by
  have hj : 1 ≤ jetPrice q m A C := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hj)
    (le_add_of_nonneg_right (sqrt_nonneg _))

namespace Data
variable [Fintype ι] [Fintype J] {M : Exterior D Q ι} {T : D.TubeWidth} {α : ι → Smooth ℝ}
    {I : Set ℝ} {W : J → Wave D I Q 2} {n : ℕ}
    {f g E : Fin 3 → Smooth (SpaceTime 3)} {p F : Smooth (SpaceTime 3)} {l : J → ℕ}
    (h : Data M T n B δ α W f g p F E) (hc : Fixed M T n C)
    (ha : Bands M.n l A) (hb : B ∈ Icc 0 1) (hd : δ ∈ Ioc 0 1)

include h hc hb hd in
theorem part_full (hk : k ≤ n) (i : Index ι J) :
    Full k (M.part α W i).val (C*B*δ⁻¹^k) := by
  have hC := hc.large
  have hB := hb.1
  rcases i with i|j
  · exact ((hc.input i (α := α) (h.slow i.1)).lower hk).mono
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ((one_le_inv₀ hd.1).mpr hd.2)))
  · exact ((h.inner.wave j).input k hk).mono (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hB hC) (pow_nonneg (inv_nonneg.mpr hd.1.le) _))

include h hc ha hb hd in
theorem scalar_bound (hm : m+2 ≤ n) :
    Full m (M.control α δ l W F).val (jetPrice (Fintype.card (Index ι J)) m A C * B * δ⁻¹^loss m) := by
  have hh := (Full.total (fun i => (ha.derivatives hd i (m+2)).mul
    (h.part_full hc hb hd hm i))).heat
  rw [M.control_eq]
  refine ((h.inner.full.lower (show m ≤ n by omega)).plus hh).mono ?_
  have hB := (pow_le_of_le_one hb.1 hb.2 (by decide : 2 ≠ (0:ℕ))).trans
    (le_mul_of_one_le_right hb.1 (one_le_pow₀ (n := loss m) ((one_le_inv₀ hd.1).mpr hd.2)))
  let X := (Fintype.card (Index ι J):ℝ) * (2^(m+2)*(A*δ⁻¹^8)^(m+2)*(C*B*δ⁻¹^(m+2)))
  change B^2+(X+(↑(3:ℕ):ℝ)*X) ≤ _
  rw [Nat.cast_ofNat]
  refine (add_le_add_left hB (X+3*X)).trans_eq ?_
  unfold X jetPrice Three.loss
  rw [show 9*(m+2) = 8*(m+2)+(m+2) by omega,pow_add δ⁻¹,pow_mul δ⁻¹,mul_pow]
  ring

include h hc ha hb hd in
theorem control (hm : m+2 ≤ n) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    let R := price D (Fintype.card (Index ι J)) m A C * B * δ⁻¹^loss m
    let hf := (singleForce_smooth 2 (M.control α δ l W F)).continuous
    Full m (M.control α δ l W F).val R ∧ 4 * ‖body D hf a (a+r)‖ ≤ R := by
  intro R hf
  have hδ := hd.1
  have hB := hb.1
  have hA := ha.large
  have hC := hc.large
  let q := Fintype.card (Index ι J)
  let H := jetPrice q m A C * B * δ⁻¹^loss m
  have hH : 0 ≤ H := by unfold H jetPrice; positivity
  have hs := h.scalar_bound hc ha hb hd hm
  have hL := scalar_le D (show ‖axis (2:Fin 3)‖ = 1 by simp [axis])
    (ζ := (M.control α δ l W F).val) hf (lt_add_of_pos_right a hr.1).le hH
    (fun z _ => (hs z).base)
  rw [add_sub_cancel_left] at hL
  have ht := hL.trans (mul_le_of_le_one_right
    (mul_nonneg hH (sqrt_nonneg (D.bulk.real univ))) (sqrt_le_one.mpr hr.2))
  have he : R = 4*(H + H*√(D.bulk.real univ)) := by unfold R price H q; ring
  rw [he]
  refine ⟨hs.mono ?_,?_⟩
  · change H ≤ _
    linarith only [hH,mul_nonneg hH (sqrt_nonneg (D.bulk.real univ))]
  exact mul_le_mul_of_nonneg_left (ht.trans (le_add_of_nonneg_left hH)) (by norm_num)

end Data

end NavierStokes.Three
