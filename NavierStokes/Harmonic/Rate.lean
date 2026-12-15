module

public import NavierStokes.Harmonic.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mass and form energy with a small time primitive

Testing the mass after subtracting p costs a term involving the time
derivative of the solution. The form identity with weight δ² absorbs it. -/

@[expose] public section

open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Harmonic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {ω M : ℝ} {P : ℝ → H →L[ℝ] H}


variable {K : ℝ} {v : V} {d g f p r : H} {L : V →L[ℝ] H}

omit [CompleteSpace V] [CompleteSpace H] in
private theorem drift (hM : 1 ≤ M) (hsmall : δ*M ≤ 1/4)
    (hb : ‖L‖ ≤ M) (h : Budget i δ K f p r) (v : V) :
    2 * ⟪i v,L v⟫ ≤ ‖v‖^2/4 + 8*M^2 * ‖i v-p‖^2 + K^2/2 := by
  have hk := h.nonneg
  have hn := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hu := (real_inner_le_norm (i v) (L v)).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hs : M * ‖i v‖ ≤ M * ‖i v-p‖ + K/4 := by
    have hx := norm_sub_norm_le (i v) p
    linarith only [mul_le_mul_of_nonneg_left hx (zero_le_one.trans hM),
      mul_le_mul_of_nonneg_left h.small (zero_le_one.trans hM),
      mul_le_mul_of_nonneg_right hsmall hk]
  linarith only [hu,mul_le_mul_of_nonneg_right hs (norm_nonneg v),
    sq_nonneg (‖v‖-8*M*‖i v-p‖),sq_nonneg (‖v‖-2*K)]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem weighted (hδ : 0 < δ) (hsmall : δ*M ≤ 1/4)
    (hb : ‖L‖ ≤ M) (h : Budget i δ K f p r) (he : d+g = f+L v) :
    δ^2*(2*⟪d,g⟫) ≤ 2*K^2 + ‖v‖^2/8 - (δ*‖d‖)^2 := by
  have hu := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hx : δ * ‖d+g‖ ≤ K + ‖v‖/4 := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (norm_add_le f (L v)) hδ.le,
      mul_le_mul_of_nonneg_left hu hδ.le,h.force,
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)]
  have hm := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow,norm_add_sq_real] at hm
  linarith only [hm,sq_nonneg (K-‖v‖/4),sq_nonneg (δ*‖g‖)]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem primitive (h : Budget i δ K f p r) (d : H) :
    -(2*⟪p,d-r⟫) ≤ 3*K^2 + (δ*‖d‖)^2 := by
  have h₁ := (abs_real_inner_le_norm p d).trans
    (mul_le_mul_of_nonneg_right h.small (norm_nonneg _))
  have h₂ := (real_inner_le_norm p r).trans
    (mul_le_mul_of_nonneg_right h.small (norm_nonneg _))
  rw [inner_sub_right]
  linarith only [(abs_le.mp h₁).1,h₂,mul_le_mul_of_nonneg_left h.derivative h.nonneg,
    sq_nonneg (K-δ*‖d‖)]


theorem rate (hM : 1 ≤ M) (hδ : 0 < δ) (hs : δ*M ≤ 1/4)
    (hb : ‖L‖ ≤ M) (h : Budget i δ K f p r) (he : d+g = f+L v)
    (ha : i.adjoint g = v) :
    2*⟪i v-p,d-r⟫ + δ^2*(2*⟪d,g⟫) ≤
      (4*M)^2 * (‖i v-p‖^2 + δ^2*‖v‖^2 + K^2) - ‖v‖^2 := by
  have h₀ : ⟪i v,g⟫ = ‖v‖^2 := by
    rw [← ContinuousLinearMap.adjoint_inner_right,ha,real_inner_self_eq_norm_sq]
  have h₁ : ⟪i v,d-r⟫ = ⟪i v,f-r⟫ + ⟪i v,L v⟫ - ‖v‖^2 := by
    have hx : d-r = f-r+L v-g := by rw [eq_sub_iff_add_eq.mpr he]; abel
    rw [hx,inner_sub_right,inner_add_right,h₀]
  rw [inner_sub_left,h₁]
  have h₂ : 1 ≤ M^2 := one_le_pow₀ hM
  linarith only [drift hM hs hb h v,weighted hδ hs hb h he,primitive h d,
    h.dual v,sq_nonneg (‖v‖-4*K),sq_nonneg K,sq_nonneg ‖v‖,
    le_mul_of_one_le_left (sq_nonneg K) h₂,
    sq_nonneg (M*‖i v-p‖),sq_nonneg (M*δ*‖v‖)]

end NavierStokes.Harmonic
