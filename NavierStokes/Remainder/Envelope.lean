module

public import NavierStokes.Remainder.DecayFlux
public import NavierStokes.Layers.SmallBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential boundary envelopes in L² with and without distance weights -/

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

variable {c δ : ℝ}

theorem envelope_continuous (D : Domain d) (c δ : ℝ) :
    Continuous (envelope D c δ) :=
  ((continuous_const.mul D.continuous_wallDist).div_const δ).rexp

theorem envelope_mass [NeZero d] (D : Domain d) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → (∫ x, envelope D c δ x ∂D.bulk) ≤ C*δ := by
  obtain ⟨F⟩ := D.defining_exists
  obtain ⟨L,hL,hl⟩ := F.wall_dist_bound
  obtain ⟨B,hB,hb⟩ := F.integral_weight
  refine ⟨B*L/c,by positivity,fun δ hδ => ?_⟩
  let μ := c / (L*δ)
  have hμ : 0 < μ := by unfold μ; positivity
  have hi : Integrable (F.weight μ) D.bulk := ((F.weight_smooth μ).continuous.continuousOn.integrableOn_compact
    D.compact_closure).mono_set subset_closure
  have hm : (∫ x, envelope D c δ x ∂D.bulk) ≤ ∫ x, F.weight μ x ∂D.bulk := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hi ?_
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    apply Real.exp_le_exp.mpr
    change -c * D.wallDist x / δ ≤ -μ * F.f x
    unfold μ
    field_simp
    linarith only [hl x hx]
  refine hm.trans ((le_div_iff₀' hμ).mpr (hb μ hμ) |>.trans ?_)
  unfold μ
  exact le_of_eq (by field_simp)

theorem envelope_square [NeZero d] (D : Domain d) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → lpNorm (envelope D c δ) 2 D.bulk ≤ C*Real.sqrt δ := by
  obtain ⟨B,hB,h⟩ := D.envelope_mass hc
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,fun δ hδ => ?_⟩
  have he := D.continuous_mem_bulk (D.envelope_continuous c δ)
  change (eLpNorm _ _ _).toReal ≤ _
  rw [← Lp.norm_toLp _ he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [l2_norm_sq,mul_pow,Real.sq_sqrt hB, Real.sq_sqrt hδ.le]
  refine le_trans ?_ (h δ hδ)
  have hi : Integrable (envelope D c δ) D.bulk := ((D.envelope_continuous c δ).continuousOn.integrableOn_compact
    D.compact_closure).mono_set subset_closure
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi
  filter_upwards [he.coeFn_toLp] with x hx
  rw [hx,Real.norm_eq_abs,sq_abs,sq]
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) Metric.infDist_nonneg) hδ.le)

theorem envelope_distance (D : Domain d) (hc : 0 < c) (hδ : 0 < δ) (x : Point d) :
    D.wallDist x * envelope D c δ x ≤
      ((2/c)*δ) * envelope D (c/2) δ x := by
  let z := (c/2)*D.wallDist x/δ
  have h : z * Real.exp (-z) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have he : envelope D c δ x = Real.exp (-z) * Real.exp (-z) := by
    rw [envelope,← Real.exp_add]
    unfold z wallDist
    congr 1
    ring
  have he' : envelope D (c/2) δ x = Real.exp (-z) := by
    unfold envelope z wallDist
    congr 1
    ring
  rw [he,he',← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hh : D.wallDist x = (2/c)*δ*z := by unfold z; field_simp
  calc
    _ = (2/c)*δ*(z*Real.exp (-z)) := by rw [← mul_assoc,← hh]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h

end NavierStokes.Domain
