module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Baire property for smooth tests on a fixed compact set

Embed a test in the countable product of bounded continuous iterated
derivatives. The uniform limit theorem for derivatives shows that the
image is closed.
-/

@[expose] public section

open Set Filter TopologicalSpace ContDiffMapSupportedIn
open scoped ContDiff Topology Distributions BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain.High

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Data (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∀ i : ℕ, E →ᵇ (E [×i]→L[ℝ] ℝ)

def jetMap (K : Compacts E) : 𝓓_{K}(E, ℝ) →L[ℝ] Data E :=
  ContinuousLinearMap.pi (structureMapCLM ℝ ⊤)

variable {K : Compacts E} {u : ℕ → 𝓓_{K}(E, ℝ)} {G : Data E}

theorem jet_uniform (ht : Tendsto (fun n => jetMap K (u n)) atTop (𝓝 G)) (i : ℕ) :
    TendstoUniformly (fun n => iteratedFDeriv ℝ i (u n)) (G i) atTop := by
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (tendsto_pi_nhds.mp ht i)
  change TendstoUniformly (fun n => ⇑(structureMapCLM ℝ ⊤ i (u n))) (G i) atTop at h
  simpa only [structureMapCLM_top_apply] using h

theorem jet_deriv (ht : Tendsto (fun n => jetMap K (u n)) atTop (𝓝 G))
    (i : ℕ) (x : E) :
    HasFDerivAt (G i) (continuousMultilinearCurryLeftEquiv ℝ (n := i) (fun _ => E) ℝ
      (G (i+1) x)) x := by
  let A := continuousMultilinearCurryLeftEquiv ℝ (n := i) (fun _ => E) ℝ
  have hf (n : ℕ) (y : E) : HasFDerivAt (iteratedFDeriv ℝ i (u n))
      ((A ∘ iteratedFDeriv ℝ (i+1) (u n)) y) y := by
    rw [show A ∘ iteratedFDeriv ℝ (i+1) (u n) = _ from fderiv_iteratedFDeriv.symm]
    have hd : ContDiff ℝ ∞ (u n) := (u n).contDiff
    exact ((contDiff_iff_continuous_differentiable.mp hd).2 i (by simp) y).hasFDerivAt
  exact hasFDerivAt_of_tendstoUniformly
    (A.isometry.uniformContinuous.comp_tendstoUniformly (jet_uniform ht (i+1))) hf
      (fun y => (jet_uniform ht i).tendsto_at y) x

theorem jetMap_closed (K : Compacts E) : IsClosed (range (jetMap K)) := by
  apply IsSeqClosed.isClosed
  intro v G hv ht
  choose u hu using hv
  have h : Tendsto (fun n => jetMap K (u n)) atTop (𝓝 G) := by simpa only [hu] using ht
  let f := continuousMultilinearCurryFin0 ℝ E ℝ ∘ G 0
  have he (i : ℕ) : iteratedFDeriv ℝ i f = G i := by
    induction i with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      ext x
      simp [f]
    | succ i ih =>
      rw [iteratedFDeriv_succ_eq_comp_left,ih]
      funext x
      rw [Function.comp_apply,(jet_deriv h i x).fderiv,LinearIsometryEquiv.symm_apply_apply]
  have hs : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_continuous_differentiable]
    simp only [he]
    exact ⟨fun i _ => (G i).continuous,fun i _ x => (jet_deriv h i x).differentiableAt⟩
  have hz : EqOn f 0 (K : Set E)ᶜ := by
    intro x hx
    have H := (jet_uniform h 0).tendsto_at x
    have he' (n) : iteratedFDeriv ℝ 0 (u n) x = 0 := by
      rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,(u n).zero_on_compl hx]
      exact map_zero _
    simp only [he',tendsto_const_nhds_iff] at H
    simp [f,← H]
  let φ : 𝓓_{K}(E, ℝ) := ⟨f,hs,hz⟩
  refine ⟨φ,?_⟩
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  change structureMapCLM ℝ ⊤ i φ x = _
  rw [structureMapCLM_top_apply]
  exact congrFun (he i) x

theorem test_completelyMetrizable (K : Compacts E) :
    IsCompletelyMetrizableSpace 𝓓_{K}(E, ℝ) := by
  have h : Topology.IsClosedEmbedding (jetMap K) :=
    ⟨(isUniformEmbedding_pi_structureMapCLM ℝ).isEmbedding,jetMap_closed K⟩
  have hh (n : ℕ) : IsCompletelyMetrizableSpace (E →ᵇ (E [×n]→L[ℝ] ℝ)) :=
    MetricSpace.toIsCompletelyMetrizableSpace (X := E →ᵇ (E [×n]→L[ℝ] ℝ))
  exact h.IsCompletelyMetrizableSpace

theorem test_baire (K : Compacts E) : BaireSpace 𝓓_{K}(E, ℝ) := by
  have := test_completelyMetrizable K
  infer_instance

end NavierStokes.Domain.High
