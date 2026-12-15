module

public import NavierStokes.Potential.ScalarCompact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Mean-zero Poincaré inequality on connected smooth domains
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set Filter Metric
open scoped Topology

variable {d : ℕ} (D : Domain d) [NeZero d]

private theorem compact_unit {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : X →L[ℝ] Y) (S : X →L[ℝ] Z) (hT : IsCompactOperator T)
    (hn : ∀ u, ‖u‖ ≤ ‖T u‖ + ‖S u‖) (hs : ∀ u, S u = 0 → u = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ≤ ‖S u‖ := by
  have hpos : ∃ c : ℝ, 0 < c ∧ ∀ u, ‖u‖ = 1 → c ≤ ‖S u‖ := by
    by_contra! h
    choose z hz hd using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
    have ht : Tendsto (fun n => S (z n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have hc : IsCompact (closure (T '' closedBall 0 1)) :=
      (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mp hT
    have hm (n : ℕ) : T (z n) ∈ closure (T '' closedBall 0 1) :=
      subset_closure ⟨z n,mem_closedBall_zero_iff.mpr (hz n).le,rfl⟩
    obtain ⟨v,_,k,hk,hv⟩ := hc.tendsto_subseq hm
    have hS := ht.comp hk.tendsto_atTop
    have hz' : CauchySeq (z ∘ k) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq (ε/2) (half_pos hε)
      obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hS.cauchySeq (ε/2) (half_pos hε)
      refine ⟨max N M,fun i hi j hj => ?_⟩
      have h₁ := hN i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj)
      have h₂ := hM i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj)
      simp only [Function.comp_apply,dist_eq_norm,← map_sub] at h₁ h₂ ⊢
      exact (hn _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hz'
    have h0 := hs a (tendsto_nhds_unique ((S.continuous.tendsto _).comp ha) hS)
    have h1 : ‖a‖ = 1 := tendsto_nhds_unique ha.norm
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hz (k n)).symm))
    simp [h0] at h1
  obtain ⟨c,hc,h⟩ := hpos
  refine ⟨c,hc,fun u => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  have hp := norm_pos_iff.mpr hu
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have h2 := h _ h1
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul] at h2
  exact (le_div_iff₀ hp).mp h2

def gradientMass : D.gradientGraph ℝ →L[ℝ] (D.Derivs ℝ × ℝ) :=
  D.scalarDeriv.prod (D.scalarMass ∘L D.scalarEmbed)

omit [NeZero d] in
theorem gradientMass_zero (u : D.gradientGraph ℝ) (hu : D.gradientMass u = 0) : u = 0 := by
  have hd : D.HasGrad u.val.fst u.val.snd := u.property
  have h1 : u.val.snd = 0 := congrArg Prod.fst hu
  have h2 : D.scalarMass u.val.fst = 0 := congrArg Prod.snd hu
  rw [h1] at hd
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (D.scalar_zero hd h2) h1))

theorem scalar_poincare :
    ∃ c : ℝ, 0 < c ∧ ∀ u : D.gradientGraph ℝ, c * ‖u‖ ≤ ‖D.gradientMass u‖ := by
  refine compact_unit D.scalarEmbed D.gradientMass D.scalarEmbed_compact ?_ D.gradientMass_zero
  intro u
  change ‖u.val‖ ≤ ‖u.val.fst‖ + max ‖u.val.snd‖ ‖D.scalarMass u.val.fst‖
  apply le_trans _ (add_le_add_right (le_max_left _ _) _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [mul_nonneg (norm_nonneg u.val.fst) (norm_nonneg u.val.snd)]

theorem meanZero_poincare :
    ∃ c : ℝ, 0 < c ∧ ∀ u : D.gradientGraph ℝ, D.scalarMass u.val.fst = 0 →
      c * ‖u‖ ≤ ‖u.val.snd‖ := by
  obtain ⟨c,hc,h⟩ := D.scalar_poincare
  refine ⟨c,hc,fun u hu => ?_⟩
  have he := h u
  change c * ‖u‖ ≤ max ‖u.val.snd‖ ‖D.scalarMass u.val.fst‖ at he
  simpa [hu] using he

end
end NavierStokes.Domain
