module

public import NavierStokes.Energy.NormalLimit
public import NavierStokes.Energy.MixedTestProjection
public import NavierStokes.Energy.MixedTestFlux
public import NavierStokes.Energy.MixedTestLimit

/-!
# From the free normal-boundary stages to the full interior weak equation

The projected stages are tested with an embedded zero-trace field. Only
these original tests enter the limiting identity. No trace constraint is
imposed on the normal velocity beyond membership in the normal graph.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

open Energy Energy.Galerkin

variable {d : ℕ} [NeZero d] (D : Domain d) (Γ : Set (Point d)) {hd : d = 2 ∨ d = 3}
  {a b : ℝ} {y : D.Velocity} {w : ∀ n, ℝ → D.mixedTrial Γ n} {k : ℕ → ℕ}
  {v : ℝ → D.NormalGraph Γ}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 240000 in
theorem mixed_fullWeak_of_limit (hab : a ≤ b) (hk : StrictMono k)
    (hw : ∀ n, D.SolvesMixed Γ hd a b y n (w n))
    (hg : WeakL2 (timeMeasure a b) atTop (fun n t => D.mixedLift Γ (k n) (w (k n) t)) v)
    {C : ℝ} (hC : ∀ n, lpNorm (fun t => D.mixedLift Γ n (w n t)) 2 (timeMeasure a b) ≤ C)
    (hfour : Tendsto (fun n => lpNorm (fun t =>
      D.normalEmbedFour Γ hd (D.mixedLift Γ (k n) (w (k n) t)) -
        D.normalEmbedFour Γ hd (v t)) 2 (timeMeasure a b)) atTop (𝓝 0)) :
    Pressure.FullWeak hd (fun t => (v t).val) a b := by
  intro φ hφ hc hs
  have hst (n : ℕ) :=
    @graphTest_embedded (D.NormalGraph Γ) D.Velocity _ (D.normalGraphInnerProduct Γ) _ _
      (D.mixedInclusion Γ) (D.mixedSpectral Γ) _ _ D.VGraph (D.Derivs (Point d)) _ _ _ _
      (D.normalGradient Γ) (D.toNormalGraph Γ) (D.normalGraph_inner Γ)
      (D.mixedInclusion_compact Γ) (D.mixedInclusion_injective Γ) (D.mixedSpectral_eq Γ)
      (D.mixedSkew Γ hd) a b hab n (w n) (hw n).ac (hw n).diff (hw n).test φ hφ hs
  have hle := @graphTest_le (D.NormalGraph Γ) D.Velocity _ (D.normalGraphInnerProduct Γ) _ _
    (D.mixedInclusion Γ) (D.mixedSpectral Γ)
  have hlim := @graphTest_tendsto (D.NormalGraph Γ) D.Velocity _ (D.normalGraphInnerProduct Γ) _ _
    (D.mixedInclusion Γ) (D.mixedSpectral Γ)
  have h₀ := @projected_skew_limit (D.NormalGraph Γ) D.Velocity (D.Derivs (Point d)) D.VGraph
    _ (D.normalGraphInnerProduct Γ) _ _ _ _ _ _ _ _ _ a b
    (D.mixedInclusion Γ) (D.normalGradient Γ) (D.toNormalGraph Γ) (D.mixedSkew Γ hd)
    (fun n => @graphTest (D.NormalGraph Γ) D.Velocity _ (D.normalGraphInnerProduct Γ) _ _
        (D.mixedInclusion Γ) (D.mixedSpectral Γ) (k n))
    (fun n => hle (k n)) (fun z => (hlim z).comp hk.tendsto_atTop)
  have h₁ := @h₀ (fun n t => D.mixedLift Γ (k n) (w (k n) t)) v hg C (fun n => hC (k n))
    (fun n t => D.mixedFlux Γ hd (D.mixedLift Γ (k n) (w (k n) t)))
    (fun t => D.mixedFlux Γ hd (v t))
    (fun n => D.mixedFlux_path_mem Γ hd (hg.mem n)) (D.mixedFlux_path_mem Γ hd hg.limit)
  have h₂ := @h₁ (D.mixedFlux_path_tendsto Γ hd hg.mem hg.limit hfour)
    (fun n t z => D.mixedSkew_toNormalGraph Γ hd _ z) φ
  have h := h₂ hφ hc (fun n => hst (k n))
  simp only [D.mixedFlux_fullRate,← add_assoc]
  exact h

variable {D Γ} {u : D.Path}

/-- The interior weak equation for the same subsequence as the mixed energy estimate. -/
theorem NormalLimit.fullWeak (h : D.NormalLimit Γ hd a b y w k u v) (hab : a ≤ b) :
    Pressure.FullWeak hd (fun t => (v t).val) a b :=
  D.mixed_fullWeak_of_limit Γ hab h.strict h.approx h.graph h.uniform h.four

end NavierStokes.Domain
