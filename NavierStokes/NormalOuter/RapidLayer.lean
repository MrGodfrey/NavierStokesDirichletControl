module

public import NavierStokes.NormalOuter.Primitive
public import NavierStokes.Remainder.Envelope
public import NavierStokes.Remainder.Rapid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorption of the normal layer in the weighted strain budget -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}


open Real Layers

variable {c C κ : ℝ}

private theorem decay (D : Domain d) (hc : 0 < c) (hd : 0 < δ) (x : Point d) :
    envelope D c δ x ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) Metric.infDist_nonneg) hd.le)

theorem layer_speed (D : Domain d) (hc : 0 < c) (hC : 0 ≤ C)
    (hd : 0 < δ) (x : Point d) {s : ℝ}
    (h : s ≤ C*(√δ)⁻¹ * envelope D c δ x) :
    √δ * s ≤ C := by
  have hu := h.trans (mul_le_of_le_one_right (by positivity) (decay D hc hd x))
  exact (mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)).trans_eq (by field_simp)

theorem layer_strain (D : Domain d) (hc : 0 < c) (hC : 0 ≤ C)
    (hd : 0 < δ) (x : Point d) {s : ℝ}
    (h : s ≤ C*(√δ)⁻¹ * δ⁻¹ * envelope D c δ x) :
    √δ * D.wallDist x * s ≤ C*(2/c) ∧
    D.wallDist x ^ 2 * s ≤ C*(2/c)*(2/(c/2))*√δ := by
  have hr : 0 ≤ D.wallDist x := Metric.infDist_nonneg
  have h₁ : D.wallDist x * s ≤ C*(√δ)⁻¹ * (2/c) * envelope D (c/2) δ x := by
    apply (mul_le_mul_of_nonneg_left h hr).trans
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (D.envelope_distance hc hd x) (by positivity)).trans_eq
    field_simp
  have hc' := half_pos hc
  constructor
  · rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_of_le_one_right (by positivity)
      (decay D hc' hd x))) (sqrt_nonneg _)).trans_eq
    field_simp
  · rw [sq,mul_assoc]
    apply (mul_le_mul_of_nonneg_left h₁ hr).trans
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left ((D.envelope_distance hc' hd x).trans
      (mul_le_of_le_one_right (by positivity) (decay D (half_pos hc') hd x)))
      (by positivity)).trans_eq
    field_simp
    rw [Real.sq_sqrt hd.le]

theorem background_bound (D : Domain d) (a b : ℝ) (hu : ContDiff ℝ ∞ U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, D.wallDist x ≤ L ∧
      ‖U (t,x)‖ ≤ L ∧ ‖fderiv ℝ (sectionAt U t) x‖ ≤ L := by
  have hK := (isCompact_Icc (a := a) (b := b)).prod D.compact_closure
  obtain ⟨l,hl⟩ := D.compact_closure.exists_bound_of_continuousOn D.continuous_wallDist.continuousOn
  obtain ⟨m,hm⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨n,hn⟩ := hK.exists_bound_of_continuousOn (matrix_smooth hu).continuous.continuousOn
  refine ⟨max |l| (max m n),le_max_of_le_left (abs_nonneg _),fun t ht x hx => ?_⟩
  have hz : (t,x) ∈ Icc a b ×ˢ closure D.carrier := ⟨ht,subset_closure hx⟩
  rw [← matrix_at hu]
  exact ⟨le_max_of_le_left ((le_abs_self _).trans
    ((hl x (subset_closure hx)).trans (le_abs_self _))),
    le_max_of_le_right (le_max_of_le_left (hm _ hz)),
    le_max_of_le_right (le_max_of_le_right (hn _ hz))⟩

end NavierStokes.NormalOuter
