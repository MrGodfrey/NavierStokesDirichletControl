module

public import NavierStokes.Spaces.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence of the trace of every H¹ field

The trace inequality turns an approximating sequence of smooth jets
into a Cauchy sequence of boundary values in the wall L² space.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smoothJets_trace [NeZero d] {z : D.Jet E} (hz : z ∈ D.smoothJets E) :
    ∃ h : D.Wall E, (z,h) ∈ D.traceJets E := by
  obtain ⟨f,hf,hc⟩ := hz
  have hm : MemLp f 2 D.surface := hf.1.continuous.memLp_of_hasCompactSupport hc
  exact ⟨hm.toLp f,f,hf,hm.coeFn_toLp⟩

variable [NeZero d] [CompleteSpace E]

theorem traceJets_cauchy {z : ℕ → D.Jet E} {h : ℕ → D.Wall E}
    (hz : CauchySeq z) (hh : ∀ n, (z n,h n) ∈ D.traceJets E) : CauchySeq h := by
  obtain ⟨C,hC,H⟩ := D.trace_bound E
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz (ε/(C+1)) (by positivity)
  refine ⟨N,?_⟩
  intro m hm n hn
  have he := H _ (subset_closure (traceJets_sub (hh m) (hh n)))
  change ‖h m - h n‖ ≤ C * ‖z m - z n‖ at he
  rw [← dist_eq_norm,← dist_eq_norm] at he
  have hlt := (lt_div_iff₀ (by positivity : 0 < C+1)).mp (hN m hm n hn)
  linarith only [he,hlt,dist_nonneg (x := z m) (y := z n)]

theorem HasGrad.exists_trace {u : D.Bulk E} {g : D.Derivs E} (hg : D.HasGrad u g) :
    ∃ h : D.Wall E, (WithLp.toLp 2 (u,g),h) ∈ closure (D.traceJets E) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hg.smooth_density
  choose h hh using fun n => smoothJets_trace (hz n)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (traceJets_cauchy ht.cauchySeq hh)
  exact ⟨w,mem_closure_of_tendsto (ht.prodMk_nhds hw) (Eventually.of_forall hh)⟩

theorem H1.existsUnique_trace {u : D.Bulk E} (hu : D.H1 u) :
    ∃! h : D.Wall E, D.HasTrace u h := by
  obtain ⟨g,hg⟩ := hu
  obtain ⟨h,hh⟩ := hg.exists_trace
  have H : D.HasTrace u h := ⟨g,hg,hh⟩
  exact ⟨h,H,fun _ hk => hk.unique H⟩

theorem h1_iff_exists_trace (u : D.Bulk E) : D.H1 u ↔ ∃ h, D.HasTrace u h :=
  ⟨fun hu => hu.existsUnique_trace.exists,fun ⟨_,hh⟩ => hh.h1⟩

end NavierStokes.Domain
