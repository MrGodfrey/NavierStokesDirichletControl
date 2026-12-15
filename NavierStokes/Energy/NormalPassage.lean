module

public import NavierStokes.Energy.MixedSkew
public import NavierStokes.Energy.MixedStage
public import NavierStokes.Energy.NormalDissipation
public import NavierStokes.Energy.NormalFrame

/-!
# Compactness and dissipation on the normal trace subspace
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

open Energy Energy.Galerkin

variable {d : ℕ} (D : Domain d) (Γ : Set (Point d)) {a b : ℝ} {y : D.Velocity}

private theorem compact_ball_of_map {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (i : V →L[ℝ] H) (hi : IsCompactOperator i) :
    IsCompact (closure (i '' Metric.closedBall 0 1)) :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall i.toLinearMap zero_lt_one).mp hi

theorem normal_mass_compact :
    IsCompact (closure (D.normalEmbed Γ '' Metric.closedBall 0 1)) :=
  @compact_ball_of_map (D.NormalGraph Γ) D.Velocity _ (D.normalGraphInnerProduct Γ) _ _
    (D.mixedInclusion Γ) (D.mixedInclusion_compact Γ)

variable [NeZero d] {f : ℕ → ℝ → D.NormalGraph Γ}

theorem normal_aubin_lions (hab : a ≤ b)
    (hequi : PairingEquicontinuous (V := D.NormalGraph Γ) (H := D.Velocity)
      (D.normalEmbed Γ) (fun n t => D.normalEmbed Γ (f n t)) a b)
    (hm : ∀ n, MemLp (f n) 2 (timeMeasure a b))
    {C : ℝ} (hc : ∀ n, lpNorm (f n) 2 (timeMeasure a b) ≤ C)
    (hb : ∀ n t, t ∈ Icc a b → ‖D.normalEmbed Γ (f n t)‖ ≤ ‖y‖)
    (hcont : ∀ n, ContinuousOn (f n) (Icc a b))
    (hi : Tendsto (fun n => D.normalEmbed Γ (f n a)) atTop (𝓝 y)) :
    ∃ (φ : ℕ → ℕ) (u : D.Path) (v : ℝ → D.NormalGraph Γ),
      StrictMono φ ∧ u a = y ∧ D.WeakOn u a b ∧ MemLp u 2 (timeMeasure a b) ∧
      Tendsto (fun n => lpNorm (fun t => D.normalEmbed Γ (f (φ n) t) - u t) 2
        (timeMeasure a b)) atTop (𝓝 0) ∧
      (∀ z : D.Velocity, TendstoUniformlyOn (fun n t => ⟪z, D.normalEmbed Γ (f (φ n) t)⟫)
        (fun t => ⟪z, u t⟫) atTop (Icc a b)) ∧
      WeakL2 (timeMeasure a b) atTop (f ∘ φ) v ∧
      (fun t => D.normalEmbed Γ (v t)) =ᵐ[timeMeasure a b] u :=
  @aubin_lions (D.NormalGraph Γ) D.Velocity _ (D.normalGraphInnerProduct Γ) _ _ _ _
    (D.mixedInclusion Γ) a b C ‖y‖ f y (D.normal_mass_compact Γ) hequi hm hc
    (norm_nonneg _) hb hcont hab hi

/-- Energy inequality from one starting time. -/
def NormalEnergyFrom (u : D.Path) (v : ℝ → D.NormalGraph Γ) (s b : ℝ) : Prop :=
  ∀ t ∈ Icc s b, ‖u t‖ ^ 2 + 2 * (∫ r in Ioc s t, ‖(v r).val.val.snd‖ ^ 2) ≤ ‖u s‖ ^ 2

theorem normal_energy_limit {u : D.Path} {v : ℝ → D.NormalGraph Γ} (hab : a ≤ b)
    (h : WeakL2 (timeMeasure a b) atTop f v)
    (hp : ∀ t ∈ Icc a b, ∀ z : D.Velocity,
      Tendsto (fun n => ⟪z, D.normalEmbed Γ (f n t)⟫) atTop (𝓝 ⟪z, u t⟫))
    (he : ∀ n, ∀ s ∈ Icc a b, D.NormalEnergyFrom Γ (fun r => D.normalEmbed Γ (f n r)) (f n) s b)
    (hu : MemLp u 2 (timeMeasure a b))
    (ht : Tendsto (fun n => lpNorm (fun t => D.normalEmbed Γ (f n t) - u t) 2
      (timeMeasure a b)) atTop (𝓝 0))
    (hi : Tendsto (fun n => D.normalEmbed Γ (f n a)) atTop (𝓝 (u a))) :
    D.NormalEnergyFrom Γ u v a b ∧ ∀ᵐ s ∂timeMeasure a b, D.NormalEnergyFrom Γ u v s b :=
  ⟨@WeakL2.dissipates_from (D.NormalGraph Γ) D.Velocity (D.Derivs (Point d))
    _ (D.normalGraphInnerProduct Γ) _ _ _ _ _ _ a b a f v u
    (D.mixedInclusion Γ) (D.normalGradient Γ) h hp
    (fun n => he n a (left_mem_Icc.mpr hab)) le_rfl hi,
   @WeakL2.dissipates_ae (D.NormalGraph Γ) D.Velocity (D.Derivs (Point d))
    _ (D.normalGraphInnerProduct Γ) _ _ _ _ _ _ a b f v u
    (D.mixedInclusion Γ) (D.normalGradient Γ) h hp he hu ht⟩

end NavierStokes.Domain
