module

public import NavierStokes.Spaces.RellichFour
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Mixed space-time interpolation for physical paths

The time measure is arbitrary, including restrictions to the different
interval conventions used for weak solutions and Galerkin stages.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace NavierStokes

namespace Energy

variable {α E F G : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Integrate a multiplicative estimate in time. The asserted finite
norms exclude the fallback value of real-valued lpNorm. -/
theorem lpNorm_of_pointwise_product {u : α → E} {v : α → F} {w : α → G}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hw : AEStronglyMeasurable w μ)
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    {p q r : ℝ≥0∞} [p.HolderTriple q r] (hr : 0 < r)
    (hp : p * ENNReal.ofReal a = 2) (hq : q * ENNReal.ofReal b = 2)
    (h : ∀ᵐ t ∂μ, ‖w t‖ ≤ C * ‖u t‖ ^ a * ‖v t‖ ^ b) :
    MemLp w r μ ∧ lpNorm w r μ ≤ C * lpNorm u 2 μ ^ a * lpNorm v 2 μ ^ b := by
  let U := fun t => ‖u t‖ ^ a
  let V := fun t => ‖v t‖ ^ b
  have he : eLpNorm w r μ ≤
      ENNReal.ofReal C * (eLpNorm u 2 μ ^ a * eLpNorm v 2 μ ^ b) := by
    refine (eLpNorm_mono_ae (g := C • (U • V)) hw ?_).trans ?_
    · filter_upwards [h] with t ht
      simp only [Pi.smul_apply, Pi.smul_apply', norm_smul, U, V, Real.norm_of_nonneg hC,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← mul_assoc]
      exact ht
    · rw [eLpNorm_const_smul C, ← ofReal_norm, Real.norm_of_nonneg hC]
      refine mul_le_mul_right ((eLpNorm_smul_le_mul_eLpNorm_of_pos
        (φ := U) (f := V) (p := p) (q := q) hr).trans ?_) _
      unfold U V
      rw [eLpNorm_norm_rpow u hu.aestronglyMeasurable ha,
        eLpNorm_norm_rpow v hv.aestronglyMeasurable hb, hp, hq]
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ha.le hu.eLpNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hb.le hv.eLpNorm_ne_top))
  refine ⟨he.trans_lt (lt_top_iff_ne_top.mpr hfin), (ENNReal.toReal_mono hfin he).trans_eq ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← mul_assoc]
  rfl

end Energy

namespace Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem time_exponents (h : d = 2 ∨ d = 3) :
    ∃ p q : ℝ≥0∞, p.HolderTriple q 2 ∧
      p * ENNReal.ofReal (1 - (d : ℝ) / 4) = 2 ∧
      q * ENNReal.ofReal ((d : ℝ) / 4) = 2 := by
  let p : ℝ≥0 := if d = 2 then 4 else 8
  let q : ℝ≥0 := if d = 2 then 4 else 8 / 3
  have hp : p ≠ 0 := by rcases h with rfl | rfl <;> norm_num [p]
  have hq : q ≠ 0 := by rcases h with rfl | rfl <;> norm_num [q]
  refine ⟨p, q, ⟨?_⟩, ?_, ?_⟩
  · rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_inv hp, ← ENNReal.coe_inv hq,
      ← ENNReal.coe_add, ← ENNReal.coe_inv (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
    rcases h with rfl | rfl <;> norm_num [p, q]
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    rcases h with rfl | rfl <;> norm_num [p]
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    rcases h with rfl | rfl <;> norm_num [q]

theorem path_four_interpolation {u : α → D.VGraph} (hu : MemLp u 2 μ) :
    lpNorm (fun t => D.VEmbedFour hd (u t)) 2 μ ≤
      interpolationConst d * lpNorm (fun t => D.VEmbed (u t)) 2 μ ^ (1 - (d : ℝ) / 4) *
      lpNorm u 2 μ ^ ((d : ℝ) / 4) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := time_exponents hd
  have ha : 0 < 1 - (d : ℝ) / 4 := by rcases hd with rfl | rfl <;> norm_num
  have hb : 0 < (d : ℝ) / 4 := by rcases hd with rfl | rfl <;> norm_num
  refine (Energy.lpNorm_of_pointwise_product (hu.continuousLinearMap_comp D.VEmbed) hu
    (hu.continuousLinearMap_comp (D.VEmbedFour hd)).aestronglyMeasurable ha hb
    (interpolationConst_nonneg d) (p := p) (q := q) (r := 2) (by norm_num) hp hq ?_).2
  filter_upwards with t
  exact (D.VEmbedFour_interpolation hd (u t)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (WithLp.norm_snd_le D.Velocity (u t).val) hb.le)
    (mul_nonneg (interpolationConst_nonneg d) (Real.rpow_nonneg (norm_nonneg _) _)))

theorem path_four_le {u : α → D.VGraph} (hu : MemLp u 2 μ) :
    lpNorm (fun t => D.VEmbedFour hd (u t)) 2 μ ≤ D.sobolevFourConst * lpNorm u 2 μ := by
  refine (lpNorm_mono_real (hu.norm.const_smul D.sobolevFourConst) ?_).trans_eq ?_
  · intro t
    exact ((D.VEmbedFour hd).le_opNorm (u t)).trans
      (mul_le_mul_of_nonneg_right (D.VEmbedFour_opNorm_le hd) (norm_nonneg _))
  · rw [lpNorm_const_smul, lpNorm_norm hu.aestronglyMeasurable]
    change ‖D.sobolevFourConst‖ * _ = _
    rw [Real.norm_of_nonneg D.sobolevFourConst_nonneg]

theorem path_four_sub_le {u v : α → D.VGraph} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    {C : ℝ} (hC : lpNorm u 2 μ ≤ C) :
    lpNorm (fun t => D.VEmbedFour hd (u t) - D.VEmbedFour hd (v t)) 2 μ ≤
      interpolationConst d *
        lpNorm (fun t => D.VEmbed (u t) - D.VEmbed (v t)) 2 μ ^ (1 - (d : ℝ) / 4) *
        (C + lpNorm v 2 μ) ^ ((d : ℝ) / 4) := by
  have h := D.path_four_interpolation hd (hu.sub hv)
  simp only [Pi.sub_apply, map_sub] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (interpolationConst_nonneg _)
    (Real.rpow_nonneg lpNorm_nonneg _)))
  exact Real.rpow_le_rpow lpNorm_nonneg
    ((lpNorm_sub_le hu (by norm_num)).trans (add_le_add_left hC _)) (by positivity)

/-- Strong convergence in L²(time; L²) upgrades to strong convergence in
L²(time; L⁴) under the uniform physical graph bound. -/
theorem path_four_tendsto {ι : Type*} {l : Filter ι}
    {u : ι → α → D.VGraph} {v : α → D.VGraph}
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : MemLp v 2 μ)
    {C : ℝ} (hC : ∀ i, lpNorm (u i) 2 μ ≤ C)
    (ht : Tendsto (fun i => lpNorm (fun t => D.VEmbed (u i t) - D.VEmbed (v t)) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => lpNorm (fun t => D.VEmbedFour hd (u i t) - D.VEmbedFour hd (v t)) 2 μ)
      l (𝓝 0) := by
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun i => D.path_four_sub_le hd (hu i) hv (hC i)) ?_
  have ha : 0 < 1 - (d : ℝ) / 4 := by rcases hd with rfl | rfl <;> norm_num
  simpa only [Real.zero_rpow ha.ne', mul_zero, zero_mul] using
    (((tendsto_const_nhds (x := interpolationConst d)).mul
      (ht.rpow_const (Or.inr ha.le))).mul
        (tendsto_const_nhds (x := (C + lpNorm v 2 μ) ^ ((d : ℝ) / 4))))

end Domain
end NavierStokes
