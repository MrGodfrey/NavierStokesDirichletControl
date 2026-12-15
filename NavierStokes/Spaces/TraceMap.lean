module

public import NavierStokes.Spaces.TraceExists
public import NavierStokes.Spaces.SmoothGradient

/-!
# The bounded linear L² trace on the full weak gradient graph
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

theorem mem_traceClosure_iff {z : D.Jet E} {h : D.Wall E} :
    (z,h) ∈ closure (D.traceJets E) ↔ D.HasGrad z.fst z.snd ∧ D.HasTrace z.fst h := by
  constructor
  · intro hp
    have hsub : D.traceJets E ⊆ Prod.fst ⁻¹' (D.gradientGraph E : Set (D.Jet E)) := by
      rintro p ⟨f,hf,_⟩
      exact hf.hasGrad
    have hcl := closure_minimal hsub ((D.gradientGraph_isClosed E).preimage continuous_fst)
    have hg := hcl hp
    change D.HasGrad z.fst z.snd at hg
    exact ⟨hg,z.snd,hg,hp⟩
  · rintro ⟨hg,hh⟩
    exact hh.mem_traceClosure hg

variable [NeZero d]

theorem graph_existsUnique_trace (z : D.gradientGraph E) : ∃! h, D.HasTrace z.val.fst h :=
  H1.existsUnique_trace ⟨z.val.snd,z.property⟩

def traceLinear (D : Domain d) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : D.gradientGraph E →ₗ[ℝ] D.Wall E where
  toFun z := (graph_existsUnique_trace z).exists.choose
  map_add' z w := (graph_existsUnique_trace (z+w)).unique (graph_existsUnique_trace (z+w)).exists.choose_spec
    ((graph_existsUnique_trace z).exists.choose_spec.add (graph_existsUnique_trace w).exists.choose_spec)
  map_smul' c z := (graph_existsUnique_trace (c • z)).unique (graph_existsUnique_trace (c • z)).exists.choose_spec
    ((graph_existsUnique_trace z).exists.choose_spec.smul c)

/-- Restriction extended continuously from the ambient smooth jets. -/
def traceMap (D : Domain d) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : D.gradientGraph E →L[ℝ] D.Wall E :=
  (D.traceLinear E).mkContinuousOfExistsBound (by
    obtain ⟨C,_,H⟩ := D.hasTrace_bound E
    exact ⟨C,fun z => H (graph_existsUnique_trace z).exists.choose_spec
      (show D.HasGrad z.val.fst z.val.snd from z.property)⟩)

theorem hasTrace_traceMap (z : D.gradientGraph E) :
    D.HasTrace z.val.fst (D.traceMap E z) := (graph_existsUnique_trace z).exists.choose_spec

theorem hasTrace_iff_traceMap (z : D.gradientGraph E) {h : D.Wall E} :
    D.HasTrace z.val.fst h ↔ D.traceMap E z = h :=
  ⟨fun hh => (hasTrace_traceMap z).unique hh,fun he => he ▸ hasTrace_traceMap z⟩

theorem traceMap_of_represents {z : D.gradientGraph E} {f : Point d → E}
    (hf : D.Represents z.val f) :
    ⇑(D.traceMap E z) =ᵐ[D.surface] f := by
  obtain ⟨M,hM⟩ := D.compact_boundary.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  have hm : MemLp f 2 D.surface := MemLp.of_bound hf.1.continuous.aestronglyMeasurable M
    (D.ae_boundary.mono fun x hx => hM x hx)
  have hh : D.HasTrace z.val.fst (hm.toLp f) :=
    ⟨z.val.snd,hf.hasGrad,subset_closure ⟨f,hf,hm.coeFn_toLp⟩⟩
  rw [(hasTrace_iff_traceMap z).mp hh]
  exact hm.coeFn_toLp

end NavierStokes.Domain
