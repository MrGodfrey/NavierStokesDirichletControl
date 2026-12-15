module

public import NavierStokes.Harmonic.ExteriorBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separate the leading mixed repair from the wall error -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

open Three

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type} {T : D.TubeWidth}
    {G : Background 3} {a b s t h τ B C K κ δ m : ℝ} {M : Exterior D Q ι}
    {j : ι × Bool} {α : ι → Smooth ℝ} {X : Osc.Field 3}

open Layers

variable {V : Point 3 → Point 3}

def leading (M : Exterior D Q ι) (j : ι × Bool) (G : Background 3) (V : Point 3 → Point 3)
    (δ : ℝ) (α : ι → Smooth ℝ) : Osc.Field 3 :=
  fun τ x => (δ*(α j.1).val τ*wave (M.n j.1) (repairFactor M j) (τ/δ^2)) • repairMix G V τ x

theorem leading_smooth (M : Exterior D Q ι) (j : ι × Bool) (G : Background 3)
    (hv : ContDiff ℝ ∞ V) (δ : ℝ) (α : ι → Smooth ℝ) :
    ContDiff ℝ ∞ (leading M j G V δ α).uncurry :=
  (((contDiff_const (c := δ)).mul ((α j.1).regular.comp contDiff_fst)).mul
    ((Trig.basic (M.n j.1) (repairFactor M j)).smooth.comp (contDiff_fst.div_const _))).smul
    (show ContDiff ℝ ∞ (repairMix G V).uncurry from repairMix_smooth G hv)

variable (P : EdgeCancel M j G s t) (T : D.TubeWidth)

theorem residual_estimate (hv : ContDiff ℝ ∞ V) (he : Fits M T j V)
    (hG : ∀ τ ∈ Icc s t, EqOn (G.slice τ) 0 (frontier D.carrier))
    (hC : 0 ≤ C) (κ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {δ B : ℝ} (R : M.oneResponse T s t j P.modes δ C κ), R.LeadingC1 →
      δ ∈ Ioc 0 1 → 0 ≤ B → ∀ (α : ι → Smooth ℝ), (∀ τ, JetBound 3 (α j.1).val τ B) →
      ∀ τ ∈ Icc s t, ∀ x ∈ D.carrier,
        ‖(remainder P R α - leading M j G V δ α) τ x‖ ≤
          (L*B)*δ^2 + (L*B)*envelope D κ δ x := by
  obtain ⟨L,hL,hl⟩ := wave_bound P
  obtain ⟨H,hH,hh⟩ := M.layer_linear T G hG hC κ
  obtain ⟨K,hK,hk⟩ := Exterior.slice_bound D G s t
  refine ⟨L+H+K*C,by positivity,?_⟩
  intro δ B R hr hd hB α hα τ ht x hx
  have h₁ := hl (δ := δ) hB α hα τ ht x hx
  have h₂ := hh R hd τ ht x hx
  have h₃ := repair_diff P T hv he R hr ht hx (hk τ ht x (subset_closure hx))
  have h₄ : ‖deriv (α j.1).val τ • R.L τ x + (α j.1).val τ • linearForce G R.L τ x‖ ≤
      B*(H*envelope D κ δ x) := by
    rw [linearForce_eq G _ τ hx,Osc.heat]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact (add_le_add (mul_le_mul_of_nonneg_right (hα τ).derivative.base (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hα τ).base (norm_nonneg _))).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h₂ hB)
  have h₅ : ‖(α j.1).val τ • (Osc.mixed G.slice R.R τ x -
      repairAmp M j δ τ • repairMix G V τ x)‖ ≤ B*(K*(C*δ^2)) := by
    rw [norm_smul]
    exact mul_le_mul (hα τ).base h₃ (norm_nonneg _) hB
  simp only [Pi.sub_apply,remainder,Pi.add_apply,Pi.smul_apply,leading]
  rw [show δ*(α j.1).val τ*wave (M.n j.1) (repairFactor M j) (τ/δ^2) =
    (α j.1).val τ * repairAmp M j δ τ by unfold repairAmp; ring,
    mul_smul,add_sub_assoc,← smul_sub]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₄)) h₅).trans ?_)
  have hp : 0 ≤ envelope D κ δ x := (Real.exp_pos _).le
  linarith only [show 0 ≤ H*B*δ^2 by positivity,
    show 0 ≤ L*B*envelope D κ δ x by positivity,show 0 ≤ K*C*B*envelope D κ δ x by positivity]


theorem residual_primitive
    (hG : ∀ τ ∈ Icc s t, EqOn (G.slice τ) 0 (frontier D.carrier))
    (hC : 0 ≤ C) (hκ : 0 < κ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {a b δ B : ℝ} (R : M.oneResponse T s t j P.modes δ C κ),
      R.LeadingC1 → s ≤ a → b ≤ t → δ ∈ Ioc 0 1 → 0 ≤ B →
      ∀ (α : ι → Smooth ℝ), (∀ τ, JetBound 3 (α j.1).val τ B) →
        Primitive (V := D.VGraph) (H := D.Velocity) D.massInclusion δ (L*B*δ*√δ) a b
          (bodySlice D (remainder_smooth P R α).continuous) := by
  obtain ⟨V,hv,_,he⟩ := M.correction_ambient T j
  obtain ⟨N,hN,hn⟩ := residual_estimate P T hv he hG hC κ
  obtain ⟨K,hK,hk⟩ := skin_primitive D hκ
  obtain ⟨H,hH,hh⟩ := repair_tone D _ (M.pos j.1) (repairFactor M j) s t
    (repairMix G V) (repairMix_smooth G hv)
  refine ⟨K*N+H,by positivity,?_⟩
  intro a b δ B R hr ha hb hd hB α hα
  have h₁ := (remainder_smooth P R α).continuous
  have h₂ := (leading_smooth M j G hv δ α).continuous
  have h₃ : Continuous (remainder P R α - leading M j G V δ α).uncurry := h₁.sub h₂
  have h₄ := hk hd (mul_nonneg hN hB) h₃ (a := a) (b := b)
    (fun τ ht => hn R hr hd hB α hα τ (Icc_subset_Icc ha hb ht))
  have h₅ := hh ha hb hd hB (α j.1) hα (bodySlice D h₂) (bodySlice_ae D h₂)
  have hs := h₄.add h₅ hd.1.le
  have hz : bodySlice D h₃ + bodySlice D h₂ = bodySlice D h₁ := by
    funext τ
    apply Lp.ext
    rw [Pi.add_apply]
    filter_upwards [Lp.coeFn_add (bodySlice D h₃ τ) (bodySlice D h₂ τ),
      bodySlice_ae D h₃ τ,bodySlice_ae D h₂ τ,bodySlice_ae D h₁ τ] with x hξ hη hθ hχ
    rw [hξ,Pi.add_apply,hη,hθ,hχ]
    exact sub_add_cancel _ _
  rw [hz] at hs
  exact hs.mono hd.1.le (le_of_eq (by ring))


end NavierStokes.Harmonic
