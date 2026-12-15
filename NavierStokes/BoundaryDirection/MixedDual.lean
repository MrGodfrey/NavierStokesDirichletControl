module

public import NavierStokes.Pressure.LiftSkew
public import NavierStokes.Energy.PhysicalStage
public import NavierStokes.BoundaryDirection.MixedLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dual estimate for mixed transport with a nonzero boundary value

Exactly one of the two fields in the flux has to be controlled in L².
The test field has zero trace, which permits moving the derivative
even when the transported velocity has a nonhomogeneous trace. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}

theorem mixed_pairing (hd : d = 2 ∨ d = 3) {u q : D.Velocity} {U : D.VelocityFour}
    (hu : ⇑U =ᵐ[D.bulk] u) (z : D.gradientGraph (Point d))
    (hq : ∀ᵐ x ∂D.bulk, q x = ∑ j, u x j • z.val.snd j x) (v : D.VGraph) :
    ⟪q,D.VEmbed v⟫ = D.mixedTrilinear U z.val.snd (D.VEmbedFour hd v) := by
  rw [L2.inner_def,D.mixedTrilinear_apply,← integral_finsetSum _ (fun i _ =>
    D.convection_integrable i U (z.val.snd i) (D.VEmbedFour hd v))]
  apply integral_congr_ae
  filter_upwards [hu,hq,D.VEmbedFour_ae hd v] with x h₁ h₂ h₃
  simp only [h₂,h₁,h₃,sum_inner,real_inner_smul_left]

theorem mixed_flux_bound (hd : d = 2 ∨ d = 3) {u q y : D.Velocity} {U : D.VelocityFour}
    (hdiv : D.DivFree u) (hu : ⇑U =ᵐ[D.bulk] u) (z : D.gradientGraph (Point d))
    (hq : ∀ᵐ x ∂D.bulk, q x = ∑ j, u x j • z.val.snd j x)
    (hR : 0 ≤ R) (h : ∀ᵐ x ∂D.bulk, ‖u x‖*‖D.H1Embed z x‖ ≤ R*‖y x‖) (v : D.VGraph) :
    |⟪q,D.VEmbed v⟫| ≤ (d:ℝ)*R*‖y‖*‖v‖ := by
  let Z := D.fourEmbed (Point d) hd z
  have he (i : Fin d) : ‖D.flux i U Z‖ ≤ R*‖y‖ := by
    rw [← Real.norm_of_nonneg hR,← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [D.flux_ae i U Z,hu,Domain.fourEmbed_ae hd z,Lp.coeFn_smul R y,h]
      with x h₁ h₂ h₃ h₄ h₅
    change Z x = D.H1Embed z x at h₃
    rw [h₁,h₂,h₃,h₄,Pi.smul_apply,norm_smul,norm_smul,Real.norm_of_nonneg hR]
    exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u x) i) (norm_nonneg _)).trans h₅
  have hm := D.mixedTrilinear_skew_full hd hdiv hu v z
  rw [mixed_pairing hd hu z hq v,← neg_eq_iff_eq_neg.mpr hm,abs_neg,
    D.mixedTrilinear_inner,← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i _ => (norm_inner_le_norm (𝕜 := ℝ) (v.val.snd i) (D.flux i U Z)).trans
    (mul_le_mul ((PiLp.norm_apply_le v.val.snd i).trans (WithLp.norm_snd_le D.Velocity v.val))
      (he i) (norm_nonneg _) (norm_nonneg _)))).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (d:ℝ) * (‖v‖ * (R * ‖y‖)) = _
  ring

theorem mixed_dual (D : Domain d) [NeZero d] (hd : d=2 ∨ d=3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : D.VGraph) (z : D.gradientGraph (Point d))
      (a b c : D.Velocity) (R S : ℝ), 0 ≤ R → 0 ≤ S → D.DivFree (D.H1Embed z) →
      (∀ᵐ x ∂D.bulk, ‖D.VEmbed w x‖ ≤ R) → (∀ᵐ x ∂D.bulk, ‖D.H1Embed z x‖ ≤ S) →
      (∀ᵐ x ∂D.bulk, a x = ∑ j, D.VEmbed w x j • w.val.snd j x) →
      (∀ᵐ x ∂D.bulk, b x = ∑ j, D.VEmbed w x j • z.val.snd j x) →
      (∀ᵐ x ∂D.bulk, c x = ∑ j, D.H1Embed z x j • w.val.snd j x) →
      ∀ v : D.VGraph, |⟪a+b+c,D.VEmbed v⟫| ≤ C*(R+S)*‖D.VEmbed w‖*‖v‖ := by
  refine ⟨1+2*d,le_add_of_nonneg_right (by positivity),?_⟩
  intro w z a b c R S hR hS hz hw hu ha hb hc v
  have hdiv := D.divFree_of_mem_H (D.VEmbed_mem w).1
  have h₁ := mixed_flux_bound hd hdiv (D.VEmbedFour_ae hd w) (D.toH1Graph w) ha hR (y := D.VEmbed w) (hw.mono fun x hx =>
    mul_le_mul_of_nonneg_right hx (norm_nonneg _)) v
  have h₂ := mixed_flux_bound hd hdiv (D.VEmbedFour_ae hd w) z hb hS (y := D.VEmbed w) (hu.mono fun x hx => by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)) v
  have h₃ := mixed_flux_bound hd hz (Domain.fourEmbed_ae hd z)
    (D.toH1Graph w) hc hS (y := D.VEmbed w) (hu.mono fun x hx =>
      mul_le_mul_of_nonneg_right hx (norm_nonneg _)) v
  rw [inner_add_left,inner_add_left]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  linarith only [show 0 ≤ (1+(d:ℝ))*R*‖D.VEmbed w‖*‖v‖ by positivity,
    show 0 ≤ S*‖D.VEmbed w‖*‖v‖ by positivity]

end NavierStokes.Linear.Boundary
