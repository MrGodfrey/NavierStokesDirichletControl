module

public import NavierStokes.Spaces.ZeroExtend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The translation bound with constant one

Differentiate the scalar pairing of a translate with a fixed integrable
L² field. For smooth compact data the derivative is uniformly bounded in
space. The final test is the difference of two translates. The estimate
on the resulting L² norm extends to the closure of compact jets.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shift_inner_integral {u : Ambient d E} {f : Point d → E} (hu : ⇑u =ᵐ[volume] f)
    (a : Point d) (g : Ambient d E) :
    ⟪shift a u, g⟫ = ∫ x, ⟪f (x + a), g x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shift_ae_eq a hu] with x hx
  rw [hx]

/-- Scalar differentiation of the translation orbit needs integrability
only of the test and square integrability of the two represented fields. -/
theorem shift_inner_derivative {u q : Ambient d E} {f : Point d → E}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hu : ⇑u =ᵐ[volume] f)
    (h : Point d) (hq : ⇑q =ᵐ[volume] (fun x => fderiv ℝ f x h))
    {g : Ambient d E} (hg : Integrable g) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪shift (s • h) u, g⟫) ⟪shift (t • h) q, g⟫ t := by
  let F := fun (s : ℝ) (x : Point d) => ⟪f (x + s • h), g x⟫
  let G := fun (s : ℝ) (x : Point d) => ⟪fderiv ℝ f (x + s • h) h, g x⟫
  have hd := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hd.bounded_above_of_compact_support (hc.fderiv ℝ)
  have hF (s : ℝ) : Integrable (F s) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (shift (s • h) u) g).congr ?_
    filter_upwards [shift_ae_eq (s • h) hu] with x hx
    dsimp only [F]
    rw [hx]
  have hG : AEStronglyMeasurable (G t) volume := by
    have he : Continuous (fun x => fderiv ℝ f (x + t • h) h) :=
      (hd.comp (continuous_id.add continuous_const)).clm_apply continuous_const
    exact he.aestronglyMeasurable.inner hg.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ s ∈ (univ : Set ℝ), ‖G s x‖ ≤ C * ‖h‖ * ‖g x‖ := by
    refine Eventually.of_forall fun x s _ => ?_
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ f (x + s • h)).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (norm_nonneg _)
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ (univ : Set ℝ), HasDerivAt (fun r => F r x) (G s x) s := by
    refine Eventually.of_forall fun x s _ => ?_
    have hh : HasDerivAt (fun r : ℝ => x + r • h) h s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const h).const_add x
    have he := (hf.differentiable (by simp) (x + s • h)).hasFDerivAt.comp_hasDerivAt s hh
    have hdg := HasDerivAt.inner ℝ he (hasDerivAt_const s (g x))
    rw [inner_zero_right, zero_add] at hdg
    exact hdg
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (x₀ := t) univ_mem (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    (hF t) hG hbound (hg.norm.const_mul (C * ‖h‖)) hdiff).2
  simp_rw [shift_inner_integral hu, shift_inner_integral hq]
  exact H

theorem shift_sub_le_of_smooth {u q : Ambient d E} {f : Point d → E}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hu : ⇑u =ᵐ[volume] f)
    (h : Point d) (hq : ⇑q =ᵐ[volume] (fun x => fderiv ℝ f x h)) :
    ‖shift h u - u‖ ≤ ‖q‖ := by
  let g := shift h u - u
  have hi : Integrable u := (hf.continuous.integrable_of_hasCompactSupport hc).congr hu.symm
  have hg : Integrable g :=
    ((shift_integrable h hi).sub hi).congr (Lp.coeFn_sub _ _).symm
  have he := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => ⟪shift (t • h) u, g⟫)
    (f' := fun t : ℝ => ⟪shift (t • h) q, g⟫)
    (fun t _ => (shift_inner_derivative hf hc hu h hq hg t).hasDerivWithinAt)
    (fun t _ => (norm_inner_le_norm _ _).trans_eq
      (congrArg (· * ‖g‖) ((shift (E := E) (t • h)).norm_map q)))
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  rw [one_smul, zero_smul, shift_zero, ← inner_sub_left, sub_zero, norm_one, mul_one] at he
  change ‖⟪g, g⟫‖ ≤ ‖q‖ * ‖g‖ at he
  rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), sq] at he
  change ‖g‖ ≤ ‖q‖
  by_cases hz : g = 0
  · rw [hz, norm_zero]
    exact norm_nonneg _
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr hz)

variable (D : Domain d)

theorem translation_compactJet {z : D.Jet E} (hz : z ∈ D.compactJets E) (h : Point d) :
    ‖shift h (D.zeroExtend z.fst) - D.zeroExtend z.fst‖ ≤ ‖h‖ * ‖z.snd‖ := by
  obtain ⟨f, hf, hc, hs⟩ := hz
  have hu := D.zeroExtend_ae_eq hf.2.1 (fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))
  exact (shift_sub_le_of_smooth hf.1 hc hu h (D.extendedDirection_ae hf hs h)).trans
    (D.extendedDirection_norm z.snd h)

theorem translation_closure {z : D.Jet E} (hz : z ∈ closure (D.compactJets E)) (h : Point d) :
    ‖shift h (D.zeroExtend z.fst) - D.zeroExtend z.fst‖ ≤ ‖h‖ * ‖z.snd‖ := by
  have hf := (D.zeroExtend (E := E)).continuous.comp (WithLp.fstL 2 ℝ (D.Bulk E) (D.Derivs E)).continuous
  have hg := (WithLp.sndL 2 ℝ (D.Bulk E) (D.Derivs E)).continuous
  exact closure_minimal (t := {z : D.Jet E |
    ‖shift h (D.zeroExtend z.fst) - D.zeroExtend z.fst‖ ≤ ‖h‖ * ‖z.snd‖})
    (fun _ hm => D.translation_compactJet hm h)
    (isClosed_le (((shift h).continuous.comp hf).sub hf).norm (continuous_const.mul hg.norm)) hz

theorem translation_V (u : D.VSpace) (h : Point d) :
    ‖shift h (D.zeroExtend (u : D.Velocity)) - D.zeroExtend (u : D.Velocity)‖ ≤
      ‖h‖ * ‖D.VGradient u‖ :=
  D.translation_closure (z := (D.VGraphEquiv u).val) (D.VGraphEquiv u).property.1.2 h

end NavierStokes.Domain
