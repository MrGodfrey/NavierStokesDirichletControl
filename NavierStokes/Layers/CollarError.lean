module

public import NavierStokes.Layers.CollarDecay

/-! # Arbitrarily high algebraic accuracy of the profile truncation -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {c : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoff_flat {t : ℝ} (h : |t| < T.radius / 2 / 2) :
    (T.cutoff : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds h)] with s hs
  exact T.cutoff.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact le_of_lt hs)

theorem cutoff_error_main (hc : 0 < c) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ z M : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ z → 0 ≤ M →
      ∀ f : ℝ → E, ContDiff ℝ ∞ f → DecayAt k f c M z →
        ‖iteratedDeriv k (fun t => (T.cutoff (δ*t) - 1) • f t) z‖ ≤
          C * M * δ^N * Real.exp (-(c/2)*z) := by
  apply cutoff_error (a := fun t => T.cutoff t - 1) (A := T.radius / 2) (L := -1)
    (T.cutoff.contDiff.sub contDiff_const) (half_pos (half_pos T.pos)) _ _ hc
  · intro t ht
    rw [(T.cutoff_flat ht).self_of_nhds,sub_self]
  · intro t ht
    rw [(T.cutoff_off ht).self_of_nhds,zero_sub]

theorem cutoff_error_deriv (hc : 0 < c) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ z M : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ z → 0 ≤ M →
      ∀ f : ℝ → E, ContDiff ℝ ∞ f → DecayAt k f c M z →
        ‖iteratedDeriv k (fun t => deriv T.cutoff (δ*t) • f t) z‖ ≤
          C * M * δ^N * Real.exp (-(c/2)*z) := by
  apply cutoff_error (A := T.radius / 2) (L := 0) T.cutoff_deriv_smooth
    (half_pos (half_pos T.pos)) _ _ hc
  · intro t ht
    rw [(T.cutoff_flat ht).deriv_eq,deriv_const']
  · intro t ht
    rw [(T.cutoff_off ht).deriv_eq,deriv_const']

theorem cutoff_error_field (hc : 0 < c) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ z M : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ z → 0 ≤ M →
      ∀ f g : ℝ → E, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        DecayAt k f c M z → DecayAt k g c M z →
        ‖iteratedDeriv k (fun t => T.cutoff (δ*t) • f t -
          (δ * deriv T.cutoff (δ*t)) • g t - f t) z‖ ≤
          C * M * δ^N * Real.exp (-(c/2)*z) := by
  obtain ⟨A,hA,ha⟩ := T.cutoff_error_main (E := E) hc k N
  obtain ⟨B,hB,hb⟩ := T.cutoff_error_deriv (E := E) hc k N
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro δ z M hδ hd hz hm f g hf hg h₁ h₂
  have hs : ContDiff ℝ ∞ (fun t : ℝ => δ*t) := contDiff_const.mul contDiff_id
  have hF : ContDiff ℝ ∞ (fun t => (T.cutoff (δ*t)-1) • f t) :=
    ((T.cutoff.contDiff.comp hs).sub contDiff_const).smul hf
  have hG : ContDiff ℝ ∞ (fun t => deriv T.cutoff (δ*t) • g t) :=
    (T.cutoff_deriv_smooth.comp hs).smul hg
  have hdG : ContDiff ℝ ∞ (fun t => δ • (deriv T.cutoff (δ*t) • g t)) :=
    (contDiff_const (c := δ)).smul hG
  have he (t : ℝ) : T.cutoff (δ*t) • f t - (δ * deriv T.cutoff (δ*t)) • g t - f t =
      (T.cutoff (δ*t)-1) • f t - δ • (deriv T.cutoff (δ*t) • g t) := by
    rw [sub_smul,one_smul,mul_smul,sub_right_comm]
  simp_rw [he]
  rw [iteratedDeriv_fun_sub (hF.contDiffAt.of_le (by simp)) (hdG.contDiffAt.of_le (by simp)),
    iteratedDeriv_fun_const_smul (hG.contDiffAt.of_le (by simp)) δ,add_mul,add_mul,add_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add (ha _ _ _ hδ hd hz hm f hf h₁) ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans (hb _ _ _ hδ hd hz hm g hg h₂)

theorem truncate_error (hc : 0 < c) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ z M : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ z → 0 ≤ M →
      ∀ (P : D.TailProfile) (y : Point d),
        DecayAt k (fun t => P.field t y) c M z →
        DecayAt k (fun t => P.tail t y) c M z →
        ‖iteratedDeriv k (fun t => (T.truncate P δ).field t y - P.field t y) z‖ ≤
          C * M * δ^N * Real.exp (-(c/2)*z) := by
  obtain ⟨C,hC,h⟩ := T.cutoff_error_field (E := Point d) hc k N
  refine ⟨C,hC,?_⟩
  intro δ z M hδ hd hz hm P y
  have hs : ContDiff ℝ ∞ (fun t : ℝ => (t,y)) := contDiff_id.prodMk contDiff_const
  exact h δ z M hδ hd hz hm (fun t => P.field t y) (fun t => P.tail t y)
    (P.smooth.comp hs) (P.regular.comp hs)

theorem truncate_error_Q (hc : 0 < c) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ z M : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ z → 0 ≤ M →
      ∀ (P : D.TailProfile) (y : Point d), DecayAt k (fun t => P.Q t y) c M z →
        ‖iteratedDeriv k (fun t => (T.truncate P δ).Q t y - P.Q t y) z‖ ≤
          C * M * δ^N * Real.exp (-(c/2)*z) := by
  obtain ⟨C,hC,h⟩ := T.cutoff_error_main (E := ℝ) hc k N
  refine ⟨C,hC,?_⟩
  intro δ z M hδ hd hz hm P y ht
  have hs : ContDiff ℝ ∞ (fun t : ℝ => (t,y)) := contDiff_id.prodMk contDiff_const
  simpa only [T.truncate_Q,smul_eq_mul,sub_mul,one_mul] using
    h δ z M hδ hd hz hm (fun t => P.Q t y) (P.Q_smooth.comp hs) ht

end NavierStokes.Domain.TubeWidth
