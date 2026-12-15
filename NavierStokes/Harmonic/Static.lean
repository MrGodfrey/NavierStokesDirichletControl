module

public import NavierStokes.Harmonic.StaticCut
public import NavierStokes.Harmonic.StaticPressure
public import NavierStokes.Harmonic.Bounds
public import NavierStokes.Linear.SmoothingRetimeJet
public import NavierStokes.Linear.SmoothingSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Static work estimate for tangential waves -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress.Line

theorem static_wave {d : ℕ} [NeZero d] (D : Domain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B δ : ℝ} {S : Set (Point d)} {I : Set ℝ} {j : Fin d}
      (W : Wave D I S j), 0 ≤ B → δ ∈ Ioc 0 1 → Full 1 W.A.uncurry B →
      ∀ τ : ℝ, Work (V := D.VGraph) (H := D.Velocity) D.massInclusion δ
        (C*B*Real.sqrt δ) (spatialPath D 2 W.smooth τ) := by
  obtain ⟨C,Y,hC,hY,h⟩ := cutoff D
  refine ⟨‖workResidual D‖ * C + Y,by positivity,?_⟩
  intro B δ S I j W hB hδ hb τ
  have hs : ContDiff ℝ ∞ (W.A τ) := W.smooth.comp (contDiff_const.prodMk contDiff_id)
  have ha (x : Point d) (_ : x ∈ D.carrier) : ‖W.A τ x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero,Function.uncurry_apply_pair] using hb (τ,x) 0 (Nat.zero_le _)
  have hd (x : Point d) (_ : x ∈ D.carrier) (i : Fin d) :
      ‖fderiv ℝ (W.A τ) x (axis i)‖ ≤ B := by
    have hm := hb (τ,x) 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hm
    have hf := (W.smooth.differentiable (by simp) (τ,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const τ x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    change HasFDerivAt (W.A τ) _ x at hf
    rw [hf.fderiv]
    change ‖fderiv ℝ W.A.uncurry (τ,x) (0,axis i)‖ ≤ B
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    simpa only [Prod.norm_def,norm_zero,axis_norm,max_eq_right zero_le_one,mul_one] using
      mul_le_mul_of_nonneg_right hm (norm_nonneg ((0:ℝ),axis i))
  have hu := spatialPath_ae D 2 W.smooth τ
  obtain ⟨z,hz,he⟩ := h hδ hB hs ha hd hu
  intro q
  refine (tangent_bound ⟨hs.contDiffOn,W.div τ⟩ (W.tangent τ) hu z q).trans ?_
  have hpos := hδ.1
  change _ ≤ _ * (‖q‖ + δ⁻¹ * ‖D.VAdjoint q‖)
  linarith only [mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg (workResidual D))
    (norm_nonneg q)),mul_le_mul_of_nonneg_left he (norm_nonneg (D.VAdjoint q)),
    show 0 ≤ Y*B*Real.sqrt δ*‖q‖ by positivity,
    show 0 ≤ ‖workResidual D‖ * C*B*Real.sqrt δ*δ⁻¹*‖D.VAdjoint q‖ by positivity]

theorem static (D : Domain 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b B δ : ℝ} {S : Set (Point 2)}
      (W : Wave D (Ioo a b) S 0), 0 ≤ B → δ ∈ Ioc 0 1 → Full 1 W.A.uncurry B →
      ∀ τ : ℝ, Work (V := D.VGraph) (H := D.Velocity) D.massInclusion δ
        (C*B*Real.sqrt δ) (spatialPath D 2 W.smooth τ) := by
  obtain ⟨C,hC,h⟩ := static_wave D
  exact ⟨C,hC,fun W => h W⟩

end NavierStokes.Harmonic
