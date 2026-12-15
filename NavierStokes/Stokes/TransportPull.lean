module

public import NavierStokes.Stokes.TransportPack

/-! # Pullback of zero-boundary jets and density of transported tests -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def Reparam.homeo (A : D.Reparam) : Point d ≃ₜ Point d :=
  ⟨⟨A.f,A.g,A.left,A.right⟩,A.smooth.continuous,A.back.continuous⟩

theorem Reparam.compact_support (A : D.Reparam) {f : Point d → Point d}
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D.carrier) :
    HasCompactSupport (f ∘ A.f) ∧ tsupport (f ∘ A.f) ⊆ D.carrier := by
  refine ⟨hc.comp_homeomorph A.homeo,fun x hx => ?_⟩
  have hy : A.f x ∈ D.carrier := hs (tsupport_comp_subset_preimage f A.smooth.continuous hx)
  have hh : A.g (A.f x) ∈ D.carrier := A.symm.bij.mapsTo hy
  rwa [A.left] at hh

namespace Motion

variable (M : D.Motion P)

def vectorPullJet (p : P) (A : D.Reparam) (z : D.Jet (Point d)) :=
  D.packJet (fun i => M.pullJet p A (D.componentJet i z))

theorem vectorPullJet_continuous (p : P) (A : D.Reparam) :
    Continuous (M.vectorPullJet p A) :=
  D.packJet_continuous.comp (continuous_pi fun i =>
    (M.pullJet p A).continuous.comp (D.componentJet i).continuous)

variable {M} {p : P} {A : D.Reparam} (ha : A.f = M.phi p)

include ha in
theorem vectorPull_represents {z : D.Jet (Point d)} {f : Point d → Point d}
    (hf : D.Represents z f) : D.Represents (M.vectorPullJet p A z) (f ∘ A.f) := by
  apply D.represents_components (hf.1.comp A.smooth)
  intro i
  rw [vectorPullJet,D.packJet_component]
  exact pull_represents ha (D.componentJet_represents i hf)

include ha in
theorem vectorPull_mem (z : D.H10Graph) : M.vectorPullJet p A z.val ∈ D.H10Graph := by
  have h : z.val ∈ closure (D.compactJets (Point d)) := z.property
  refine closure_minimal ?_ (isClosed_closure.preimage
    (M.vectorPullJet_continuous p A)) h
  rintro v ⟨f,hf,hc,hs⟩
  exact subset_closure ⟨f ∘ A.f,vectorPull_represents ha hf,A.compact_support hc hs⟩

def pullDirichlet (ha : A.f = M.phi p) (z : D.H10Graph) : D.H10Graph :=
  ⟨M.vectorPullJet p A z.val,vectorPull_mem ha z⟩

def pullPair (ha : A.f = M.phi p) (Z : D.StokesX) : D.StokesX :=
  (pullDirichlet ha Z.1,A.pull Z.2)

theorem pullDirichlet_component [NeZero d] (ha : A.f = M.phi p) (z : D.H10Graph) (i : Fin d) :
    D.componentH1 i (pullDirichlet ha z) = pullH1 ha (D.componentH1 i z) :=
  Subtype.ext (D.packJet_component (fun j => M.pullJet p A (D.componentJet j z.val)) i)

include ha in
theorem pullDirichlet_test {v : D.H10Graph} {f : Point d → Point d}
    (hf : D.Represents v.val f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ D.carrier) :
    ∃ w, pullDirichlet ha w = v := by
  obtain ⟨z,hz⟩ := D.vector_jet_exists (hf.1.comp A.back)
  have h : z ∈ D.compactJets (Point d) := ⟨f ∘ A.g,hz,A.symm.compact_support hc hs⟩
  refine ⟨⟨z,subset_closure h⟩,D.dirichlet_ext (Lp.ext ?_)⟩
  refine (vectorPull_represents ha hz).2.1.trans (EventuallyEq.trans ?_ hf.2.1.symm)
  exact ae_of_all _ fun x => congrArg f (A.left x)

include ha in
theorem pullPair_ext {F G : D.StokesDual}
    (h : ∀ Z, F (pullPair ha Z) = G (pullPair ha Z)) : F = G := by
  apply ContinuousLinearMap.ext
  rintro ⟨z,q⟩
  obtain ⟨w,ht,hw⟩ := D.dirichlet_density z
  have hp : Tendsto (fun n => (w n,q)) atTop (𝓝 (z,q)) := ht.prodMk_nhds tendsto_const_nhds
  apply tendsto_nhds_unique ((F.continuous.tendsto _).comp hp)
  refine ((G.continuous.tendsto _).comp hp).congr' (Eventually.of_forall fun n => ?_)
  obtain ⟨f,hf,hc,hs⟩ := hw n
  obtain ⟨v,hv⟩ := pullDirichlet_test ha hf hc hs
  have he := h (v,A.symm.pull q)
  rw [pullPair,hv,A.pull_symm] at he
  exact he.symm

end Motion
end NavierStokes.Domain
