module

public import NavierStokes.Remainder.Envelope
public import NavierStokes.Pressure.TestPathMomentum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform integral estimates for a bulk error plus a localized wall error -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section

namespace NavierStokes.Domain

open Observability.Heat

variable {d : ℕ} {D : Domain d} {x : Point d}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Point d → E}


open Layers

variable {c δ A B : ℝ}

omit [InnerProductSpace ℝ E] in
theorem lpNorm_envelope (hu : Continuous u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ x ∈ D.carrier, ‖u x‖ ≤ A + B * envelope D c δ x) :
    lpNorm u 2 D.bulk ≤ A * lpNorm (fun _ : Point d => (1:ℝ)) 2 D.bulk +
      B * lpNorm (envelope D c δ) 2 D.bulk := by
  let q : Point d → ℝ := fun _ => 1
  have hq : Continuous q := continuous_const
  have hi := D.continuous_mem_bulk (hq.const_smul A)
  have hj := D.continuous_mem_bulk ((D.envelope_continuous c δ).const_smul B)
  have he : lpNorm u 2 D.bulk ≤ lpNorm (A • q + B • envelope D c δ) 2 D.bulk := by
    refine ENNReal.toReal_mono (hi.add hj).eLpNorm_ne_top (eLpNorm_mono_ae_real
      hu.aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    simpa only [Pi.add_apply,Pi.smul_apply,q,smul_eq_mul,mul_one] using h x hx
  refine he.trans ((lpNorm_add_le hi (by norm_num)).trans ?_)
  change lpNorm (A • q) 2 D.bulk + lpNorm (B • envelope D c δ) 2 D.bulk ≤ _
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnNorm,coe_nnNorm,Real.norm_of_nonneg hA,
    Real.norm_of_nonneg hB]

theorem layer_norms [NeZero d] (D : Domain d) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ A B : ℝ}, 0 < δ → 0 ≤ A → 0 ≤ B →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Point d → E},
      Continuous u → (∀ x ∈ D.carrier, ‖u x‖ ≤ A + B * envelope D c δ x) →
      lpNorm u 2 D.bulk ≤ C * (A + B * Real.sqrt δ) ∧
      lpNorm (fun x => D.wallDist x • u x) 2 D.bulk ≤
        C * (A + B * δ * Real.sqrt δ) := by
  obtain ⟨Y,_,hy⟩ := D.envelope_square hc
  obtain ⟨Z,_,hz⟩ := D.envelope_square (half_pos hc)
  obtain ⟨L,hl⟩ := D.compact_closure.exists_bound_of_continuousOn D.continuous_wallDist.continuousOn
  let V := lpNorm (fun _ : Point d => (1:ℝ)) 2 D.bulk
  let C := max 1 (max (max V Y) (max (|L| * V) ((2/c)*Z)))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have h₁ : V ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : Y ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : |L| * V ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : (2/c)*Z ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hC,?_⟩
  intro δ A B hδ hA hB E _ _ u hu h
  constructor
  · refine (lpNorm_envelope hu hA hB h).trans ?_
    have hh := mul_le_mul_of_nonneg_left (hy δ hδ) hB
    change A * V + _ ≤ _
    linarith only [hh,mul_le_mul_of_nonneg_right h₁ hA,
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg hB (Real.sqrt_nonneg δ))]
  have hh (x) (hx : x ∈ D.carrier) :
      ‖D.wallDist x • u x‖ ≤ A * |L| + (B*((2/c)*δ)) * envelope D (c/2) δ x := by
    rw [norm_smul,Real.norm_of_nonneg (wallDist_pos hx).le]
    have hw : D.wallDist x ≤ |L| := (le_abs_self _).trans
      ((hl x (subset_closure hx)).trans (le_abs_self _))
    linarith only [mul_le_mul_of_nonneg_left (h x hx) (wallDist_pos hx).le,
      mul_le_mul_of_nonneg_left hw hA,mul_le_mul_of_nonneg_left
        (D.envelope_distance hc hδ x) hB]
  refine (lpNorm_envelope (D.continuous_wallDist.smul hu) (by positivity) (by positivity)
    hh).trans ?_
  change A * |L| * V + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₃ hA,
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ B*δ*Real.sqrt δ by positivity),
    mul_le_mul_of_nonneg_left (hz δ hδ) (show 0 ≤ B*((2/c)*δ) by positivity)]

end NavierStokes.Domain
