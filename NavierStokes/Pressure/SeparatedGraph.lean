module

public import NavierStokes.Pressure.TestPathMomentum

/-!
# Graph representative of a Leray–Hopf velocity

The jet is an L² path in the ambient product. Orthogonal projection
fixes it almost everywhere and defines the path on all exceptional times.
-/

@[expose] public section

namespace NavierStokes.Domain
noncomputable section

open Set MeasureTheory Filter

variable {d : ℕ} {D : Domain d} {a b : ℝ} {u : D.Path} {f : Force d}
  {g : ℝ → D.Derivs (Point d)} {x : D.Velocity}

theorem TimeH1.memLp_jet (h : D.TimeH1 u g a b) :
    MemLp (fun t => (WithLp.toLp 2 (u t,g t) : D.Jet (Point d))) 2 (timeMeasure a b) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ D.Velocity (D.Derivs (Point d))).symm
  have h₁ := (ContinuousLinearMap.inl ℝ D.Velocity (D.Derivs (Point d))).comp_memLp' h.1
  have h₂ := (ContinuousLinearMap.inr ℝ D.Velocity (D.Derivs (Point d))).comp_memLp' h.2.1
  have hp : MemLp (fun t => (u t,g t)) 2 (timeMeasure a b) := by
    refine (h₁.add h₂).ae_eq (Eventually.of_forall fun t => ?_)
    change (u t, (0 : D.Derivs (Point d))) + (0, g t) = _
    simp
  exact L.toContinuousLinearMap.comp_memLp' hp

theorem TimeH1.exists_graph (h : D.TimeH1 u g a b)
    (hD : ∀ᵐ t ∂timeMeasure a b, u t ∈ D.V) :
    ∃ v : ℝ → D.VGraph, MemLp v 2 (timeMeasure a b) ∧
      ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t ∧ (v t).val.snd = g t := by
  refine ⟨_, D.VGraph.orthogonalProjectionOnto.comp_memLp' h.memLp_jet, ?_⟩
  filter_upwards [hD, h.2.2] with t ht hg
  let z : D.Jet (Point d) := WithLp.toLp 2 (u t,g t)
  have hm : z ∈ D.VGraph := (D.mem_VGraph_iff _).mpr ⟨ht,hg⟩
  have he : (D.VGraph.orthogonalProjectionOnto z).val = z :=
    Submodule.starProjection_eq_self_iff.mpr hm
  exact ⟨congrArg WithLp.fst he, congrArg WithLp.snd he⟩

theorem LerayHopf.exists_graph (h : D.LerayHopf x f u a b) :
    ∃ v : ℝ → D.VGraph, MemLp v 2 (timeMeasure a b) ∧
      ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t := by
  obtain ⟨_, hg, _⟩ := h.energy
  obtain ⟨v,hv,he⟩ := hg.exists_graph h.dirichlet
  exact ⟨v,hv,he.mono fun _ ht => ht.1⟩

end
end NavierStokes.Domain
