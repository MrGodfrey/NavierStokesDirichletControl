module

public import NavierStokes.Spaces.VApproximation

/-!
# Solenoidal density in the zero-trace H¹ space

Weak approximation in the ambient jet space gives norm density by double
orthogonality. The argument applies to domains with arbitrary topology.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

variable [NeZero d] (D)

theorem closure_smoothSolenoidalJets_eq_VGraph :
    closure (D.smoothSolenoidalJets : Set (D.Jet (Point d))) = (D.VGraph : Set (D.Jet (Point d))) := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ hz => hz.1) D.VGraph_isClosed
  intro z hz
  change z ∈ D.smoothSolenoidalJets.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  obtain ⟨F⟩ := D.inwardFlow_exists
  obtain ⟨S⟩ := F.approx_exists
  have he (n : ℕ) : ⟪v,S.jet z n⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hv _ (S.jet_mem hz n)
  exact tendsto_nhds_unique (S.jet_weak z v) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (he n).symm))

theorem VGraph_smooth_approx (z : D.VGraph) :
    ∃ w : ℕ → D.VGraph, (∀ n, (w n).val ∈ D.smoothSolenoidalJets) ∧
      Tendsto w atTop (𝓝 z) := by
  have hz : z.val ∈ closure (D.smoothSolenoidalJets : Set (D.Jet (Point d))) := by
    rw [D.closure_smoothSolenoidalJets_eq_VGraph]
    exact z.property
  obtain ⟨x,hx,h⟩ := mem_closure_iff_seq_limit.mp hz
  exact ⟨fun n => ⟨x n,(hx n).1⟩,hx,tendsto_subtype_rng.mpr h⟩

theorem V_smooth_approx {y : D.Velocity} (hy : y ∈ D.V) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ D.smoothSolenoidal, D.SmallH1 (v - y) ε := by
  obtain ⟨g,hg,_⟩ := hy.2
  let z : D.Jet (Point d) := WithLp.toLp 2 (y,g)
  have hz : z ∈ closure (D.smoothSolenoidalJets : Set (D.Jet (Point d))) := by
    rw [D.closure_smoothSolenoidalJets_eq_VGraph]
    exact (D.mem_VGraph_iff z).mpr ⟨hy,hg⟩
  obtain ⟨w,hw,h⟩ := Metric.mem_closure_iff.mp hz ε hε
  rw [dist_comm,dist_eq_norm] at h
  exact ⟨w.fst,hw.2,w.snd - g,((D.mem_VGraph_iff w).mp hw.1).2.sub hg,h⟩

end NavierStokes.Domain
