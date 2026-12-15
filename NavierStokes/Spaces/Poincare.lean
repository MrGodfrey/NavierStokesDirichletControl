module

public import NavierStokes.Spaces.Translation

/-!
# Poincaré inequality from translation of the zero extension
-/

@[expose] public section

open Set MeasureTheory Metric

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A translation longer than the diameter leaves the original value as
the whole difference on the domain. -/
theorem norm_le_far_shift (u : D.Bulk E) {h : Point d} (hh : diam D.carrier < ‖h‖) :
    ‖u‖ ≤ ‖shift h (D.zeroExtend u) - D.zeroExtend u‖ := by
  conv_lhs => rw [← D.zeroExtend.norm_map u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [D.zeroExtend_ae u, shift_ae_eq h (D.zeroExtend_ae u),
    Lp.coeFn_sub (shift h (D.zeroExtend u)) (D.zeroExtend u)] with x hx hy he
  rw [he, Pi.sub_apply, hx, hy]
  by_cases hmem : x ∈ D.carrier
  · have hn : x + h ∉ D.carrier := by
      intro hn
      exact hh.not_ge ((dist_self_add_right h x).symm.le.trans
        (dist_le_diam_of_mem D.bounded hmem hn))
    rw [indicator_of_notMem hn, zero_sub, norm_neg]
  · rw [indicator_of_notMem hmem, norm_zero]
    exact norm_nonneg _

/-- The constant is the domain diameter. The limiting argument uses
translations of every length strictly larger than that diameter. -/
theorem poincare_closure [NeZero d] {z : D.Jet E} (hz : z ∈ closure (D.compactJets E)) :
    ‖z.fst‖ ≤ diam D.carrier * ‖z.snd‖ := by
  have he : ∀ᶠ r : ℝ in nhdsWithin (diam D.carrier) (Ioi (diam D.carrier)),
      ‖z.fst‖ ≤ r * ‖z.snd‖ := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : diam D.carrier < r := hr
    obtain ⟨h, hh⟩ := exists_norm_eq (Point d) (diam_nonneg.trans hr'.le)
    rw [← hh]
    exact (D.norm_le_far_shift z.fst (hr'.trans_eq hh.symm)).trans (D.translation_closure hz h)
  have ht : Continuous (fun r : ℝ => r * ‖z.snd‖) := continuous_id.mul continuous_const
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht.continuousWithinAt he

theorem poincare_H10 [NeZero d] {u : D.Bulk E} {g : D.Derivs E}
    (hu : D.H10 u) (hg : D.HasGrad u g) [CompleteSpace E] :
    ‖u‖ ≤ diam D.carrier * ‖g‖ := by
  obtain ⟨q, hq, hc⟩ := hu
  rw [hq.unique hg] at hc
  exact D.poincare_closure hc

theorem poincare_V [NeZero d] (v : D.VSpace) :
    ‖(v : D.Velocity)‖ ≤ diam D.carrier * ‖D.VGradient v‖ :=
  D.poincare_closure (z := (D.VGraphEquiv v).val) (D.VGraphEquiv v).property.1.2

end NavierStokes.Domain
