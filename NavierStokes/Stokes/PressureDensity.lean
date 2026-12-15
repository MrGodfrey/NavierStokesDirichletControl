module

public import NavierStokes.Stokes.PressurePatch
import Mathlib.Tactic.Positivity

/-! # Vanishing trace characterizes the closure of compactly supported smooth jets -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff Topology Pointwise

noncomputable section
namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] {D : Domain d} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Cutoff

variable (χ : Cutoff d)

theorem approxJet_compact {u : D.Bulk E} {g : D.Derivs E} (hg : D.HasGrad u g) (ht : D.HasTrace u 0) (k : Kernel d)
    (hk : tsupport χ.val ∩ (closure D.carrier + tsupport k.weight) ⊆ D.carrier) :
    χ.approxJet k u g ∈ D.compactJetSpace E := by
  let F := k.mollify (D.zeroExtend u)
  have hF : ContDiff ℝ ∞ F := k.mollify_smooth _
  refine ⟨fun x => χ.val x • F x, ⟨χ.smooth.smul hF,?_,?_⟩,χ.compact.smul_right,?_⟩
  · refine (χ.act_ae (k.approx u)).trans ?_
    filter_upwards [k.approx_ae u] with x hx
    rw [hx]
  · intro i
    refine (χ.localJet_ae (k.approx u) (WithLp.toLp 2 fun j : Fin d => k.approx (g j)) i).trans ?_
    filter_upwards [k.approx_ae u,k.approx_ae (g i),ae_restrict_mem D.isOpen.measurableSet]
      with x hx hi hxD
    change χ.val x • k.approx (g i) x + _ = _
    rw [hx,hi,fderiv_fun_smul (χ.smooth.differentiable (by simp) x)
      (hF.differentiable (by simp) x), add_apply,
      smul_apply,ContinuousLinearMap.smulRight_apply]
    rw [show fderiv ℝ F x (axis i) = _ from ZeroBoundary.mollify_gradient k hg ht x i]
  · intro x hx
    exact hk ⟨tsupport_smul_subset_left χ.val F hx,
      ZeroBoundary.mollify_support k u (tsupport_smul_subset_right χ.val F hx)⟩

theorem localJet_compact {u : D.Bulk E} {g : D.Derivs E}
    (hg : D.HasGrad u g) (ht : D.HasTrace u 0) {U : Set (Point d)} (hU : ZeroBoundary.Patch D U) (hs : tsupport χ.val ⊆ U) :
    χ.localJet u g ∈ (D.compactJetSpace E).topologicalClosure := by
  let r := fun n : ℕ => (1 : ℝ) / (n + 1)
  choose k hδ hk using fun n : ℕ => hU (r n) (by unfold r; positivity)
  have hlim (v : D.Bulk E) : Tendsto (fun n => (k n).approx v) atTop (𝓝 v) :=
    Kernel.approx_tendsto tendsto_one_div_add_atTop_nhds_zero_nat hδ v
  have hf := ((χ.act D).continuous.tendsto _).comp (hlim u)
  have hi (i : Fin d) := (((χ.act D).continuous.tendsto _).comp (hlim (g i))).add
    ((((χ.deriv i).act D).continuous.tendsto _).comp (hlim u))
  have hd : Tendsto (fun n => (χ.approxJet (k n) u g).snd) atTop (𝓝 (χ.localJet u g).snd) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d => D.Bulk E)).continuousAt.tendsto.comp ?_
    exact tendsto_pi_nhds.mpr hi
  have H : Tendsto (fun n => χ.approxJet (k n) u g) atTop (𝓝 (χ.localJet u g)) :=
    (WithLp.prod_continuous_toLp 2 (D.Bulk E) (D.Derivs E)).continuousAt.tendsto.comp
      (hf.prodMk_nhds hd)
  exact mem_closure_of_tendsto H (Eventually.of_forall fun n =>
    χ.approxJet_compact hg ht (k n) ((inter_subset_inter_left _ hs).trans (hk n)))

end Cutoff

theorem HasTrace.compact_density {u : D.Bulk E} {g : D.Derivs E}
    (ht : D.HasTrace u 0) (hg : D.HasGrad u g) :
    WithLp.toLp 2 (u,g) ∈ closure (D.compactJets E) := by
  choose U ho hx hU using fun x : closure D.carrier => ZeroBoundary.exists_patch x.property
  have hcov : closure D.carrier ⊆ ⋃ x, U x := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩
  obtain ⟨s,f,V,hV,hKV,hf,hs⟩ := finite_smooth_partition U ho D.compact_closure hcov
  let χ := fun j => (⟨f j,(hf j).1,(hf j).2.1⟩ : Cutoff d)
  rw [← Cutoff.sum_localJet χ s hV (subset_closure.trans hKV) hs u g]
  exact (D.compactJetSpace E).topologicalClosure.sum_mem fun j _ =>
    (χ j).localJet_compact hg ht (hU j) (hf j).2.2.1

theorem HasTrace.h10 {u : D.Bulk E} (ht : D.HasTrace u 0) : D.H10 u := by
  obtain ⟨g,hg⟩ := ht.h1
  exact ⟨g,hg,ht.compact_density hg⟩

theorem h10_iff_zero_trace {u : D.Bulk E} : D.H10 u ↔ D.HasTrace u 0 :=
  ⟨H10.zero_trace,HasTrace.h10⟩

end NavierStokes.Domain
