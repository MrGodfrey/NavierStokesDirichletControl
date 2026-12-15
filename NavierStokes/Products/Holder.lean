module

public import NavierStokes.Products.Weak
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# L² products of three sixth-power integrable factors
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace NavierStokes.Products

local instance six_six_three : ENNReal.HolderTriple 6 6 3 := by
  constructor
  rw [← ENNReal.coe_ofNat 6, ← ENNReal.coe_ofNat 3, ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
  norm_num

local instance three_six_two : ENNReal.HolderTriple 3 6 2 := by
  constructor
  rw [← ENNReal.coe_ofNat 3, ← ENNReal.coe_ofNat 6, ← ENNReal.coe_ofNat 2,
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
  norm_num

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h z : α → ℝ}

theorem lp_mul_bound {p q r : ℝ≥0∞} [p.HolderTriple q r] (hr : 0 < r)
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    lpNorm (f*g) r μ ≤ lpNorm f p μ * lpNorm g q μ := by
  have he : eLpNorm (f*g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) hr
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    hg.eLpNorm_ne_top) he).trans_eq ENNReal.toReal_mul

theorem triple (hf : MemLp f 6 μ) (hg : MemLp g 6 μ) (hh : MemLp h 6 μ) :
    MemLp (f*g*h) 2 μ ∧ lpNorm (f*g*h) 2 μ ≤ lpNorm f 6 μ * lpNorm g 6 μ * lpNorm h 6 μ := by
  have hfg : MemLp (f*g) 3 μ := hf.mul hg
  exact ⟨hfg.mul hh,(lp_mul_bound (by norm_num : (0:ℝ≥0∞) < 2) hfg hh).trans
    (mul_le_mul_of_nonneg_right (lp_mul_bound (by norm_num : (0:ℝ≥0∞) < 3) hf hg) lpNorm_nonneg)⟩

theorem triple_bound (hf : MemLp f 6 μ) (hg : MemLp g 6 μ) (hh : MemLp h 6 μ)
    (hz : AEStronglyMeasurable z μ) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ᵐ x ∂μ, ‖z x‖ ≤ M * (‖f x‖ * ‖g x‖ * ‖h x‖)) :
    MemLp z 2 μ ∧ lpNorm z 2 μ ≤ M * (lpNorm f 6 μ * lpNorm g 6 μ * lpNorm h 6 μ) := by
  obtain ⟨ht,ht'⟩ := triple hf hg hh
  have hk := ht.const_smul M
  have he : ∀ᵐ x ∂μ, ‖z x‖ ≤ ‖(M • (f*g*h)) x‖ := by
    filter_upwards [hb] with x hx
    simpa only [Pi.smul_apply,Pi.mul_apply,norm_smul,Real.norm_of_nonneg hm,norm_mul] using hx
  refine ⟨hk.of_le hz he,?_⟩
  have ht'' : lpNorm z 2 μ ≤ lpNorm (M • (f*g*h)) 2 μ :=
    ENNReal.toReal_mono hk.eLpNorm_ne_top (eLpNorm_mono_ae hz he)
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg hm] at ht''
  exact ht''.trans (mul_le_mul_of_nonneg_left ht' hm)

end NavierStokes.Products
