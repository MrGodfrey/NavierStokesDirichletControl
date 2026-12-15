module

public import NavierStokes.Harmonic.Spacetime
public import NavierStokes.Layers.FourierPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An oscillatory primitive for the first harmonic repair -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Osc

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b s t δ B M : ℝ} {Y : ℝ → H} {α : Smooth ℝ}

private theorem slow_amplitude (hY : ContDiff ℝ ∞ Y)
    (hM : 0 ≤ M) (hy : ∀ τ ∈ Icc s t, JetBound 1 Y τ M)
    (ha : s ≤ a) (hb : b ≤ t) (hd : δ ∈ Ioc 0 1) (hB : 0 ≤ B)
    (hα : ∀ τ, JetBound 3 α.val τ B) (c : ℝ) :
    Slow δ (2*M*|c| *B*δ^2) a b (fun τ => (δ * α.val τ * c) • Y τ) := by
  have hg : ContDiff ℝ ∞ (fun τ => α.val τ • Y τ) := (Smooth.regular α).smul hY
  have he : (fun τ => (δ * α.val τ * c) • Y τ) =
      (δ*c) • (fun τ => α.val τ • Y τ) := by
    funext τ
    rw [Pi.smul_apply,smul_smul,mul_right_comm]
  rw [he]
  have hδ := hd.1
  have hj (τ) (ht : τ ∈ Icc a b) :
      JetBound 1 ((δ*c) • (fun τ => α.val τ • Y τ)) τ (δ*|c| *(2*B*M)) := by
    have hu : JetBound 1 (fun τ => α.val τ • Y τ) τ (2*B*M) := by
      have hz := ((hα τ).lower (by decide : 1 ≤ 3)).bilinear
        (hy τ (Icc_subset_Icc ha hb ht)) (Smooth.regular α).contDiffOn hY.contDiffOn
        isOpen_univ (mem_univ _) (ContinuousLinearMap.lsmul ℝ ℝ (E := H))
      refine hz.mono ?_
      rw [pow_one]
      exact mul_le_of_le_one_left (by positivity) ContinuousLinearMap.opNorm_lsmul_le
    intro j hj
    rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_eq_abs,abs_mul,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (hu j hj) (by positivity)
  refine ⟨(hg.const_smul _).of_le (by simp),fun τ ht => ?_,fun τ ht => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hj τ ht).base hd.1.le).trans_eq (by ring)
  · exact (mul_le_mul (pow_le_of_le_one hd.1.le hd.2 (by decide : 2 ≠ (0:ℕ)))
      (hj τ ht).derivative.base (norm_nonneg _) hd.1.le).trans_eq (by ring)

private theorem phase_split (n : ℕ) (u : ℂ) (τ δ : ℝ) :
    Layers.wave n u (τ/δ^2) =
      u.re * Real.cos ((n:ℝ)/δ^2*τ) + (-u.im) * Real.sin ((n:ℝ)/δ^2*τ) := by
  rw [show (n:ℝ)/δ^2*τ = (n:ℝ)*(τ/δ^2) by ring]
  generalize τ / δ ^ 2 = θ
  simp [Layers.wave,Layers.phase,Complex.exp_re,Complex.exp_im,sub_eq_add_neg]

theorem repair_tone (D : Domain 3) (n : ℕ) (hn : 0 < n) (u : ℂ) (s t : ℝ) (X : Field 3)
    (hX : ContDiff ℝ ∞ X.uncurry) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b δ B : ℝ}, s ≤ a → b ≤ t → δ ∈ Ioc 0 1 → 0 ≤ B →
      ∀ α : Smooth ℝ, (∀ τ, JetBound 3 α.val τ B) → ∀ f : D.Path,
      (∀ τ, ⇑(f τ) =ᵐ[D.bulk] (fun x =>
        (δ*α.val τ*Layers.wave n u (τ/δ^2)) • X τ x)) →
      Primitive (V := D.VGraph) (H := D.Velocity) D.massInclusion δ (C*B*δ*Real.sqrt δ) a b f := by
  let Y := spatialPath D 2 hX
  have hY : ContDiff ℝ ∞ Y := slice_smooth D hX
  obtain ⟨M,hM,hy⟩ := JetBound.compact hY (isCompact_Icc (a := s) (b := t)) 1
  let C := 4*M*(|u.re|+|u.im|)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro a b δ B ha hb hd hB α hα f hf
  have hδ := hd.1
  let ν := (n:ℝ)/δ^2
  have hν : 1 ≤ δ^2 * ν := by
    unfold ν
    rw [mul_div_cancel₀ _ (by positivity)]
    exact_mod_cast hn
  have h := slow_amplitude hY hM hy ha hb hd hB hα
  have hc := (h u.re).cosine (i := D.massInclusion) D.VEmbed_norm_le hd hν
  have hs := (h (-u.im)).sin (i := D.massInclusion) D.VEmbed_norm_le hd hν
  have he : f = (fun τ => Real.cos (ν*τ) • (δ*α.val τ*u.re) • Y τ) +
      (fun τ => Real.sin (ν*τ) • (δ*α.val τ*(-u.im)) • Y τ) := by
    funext τ
    rw [Pi.add_apply,smul_smul,smul_smul,← add_smul]
    have hu : Real.cos (ν*τ)*(δ*α.val τ*u.re) + Real.sin (ν*τ)*(δ*α.val τ*(-u.im)) =
        δ*α.val τ*Layers.wave n u (τ/δ^2) := by
      unfold ν
      rw [phase_split]
      ring
    rw [hu]
    apply Lp.ext
    refine (hf τ).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ (Y τ)).symm)
    filter_upwards [spatialPath_ae D 2 hX τ] with x hx
    rw [Pi.smul_apply,show Y τ x = _ from hx]
  rw [he]
  refine (hc.add hs hδ.le).mono hδ.le ?_
  have h₁ : δ ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le (by nlinarith only [hd.1,hd.2])
  rw [abs_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (mul_nonneg hC hB) hδ.le))
  exact le_of_eq (by unfold C; ring)

end NavierStokes.Harmonic
