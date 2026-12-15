module

public import NavierStokes.Stokes.TransportLoad

/-! # Smooth orbits of both unknowns under wall-preserving maps -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {f : D.Velocity} {g : Fin d → Point d → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
  (he : ∀ i, ⇑(D.componentBulk i f) =ᵐ[D.bulk] g i)

namespace Motion

variable (M : D.Motion P)

def PairTransport (U : D.StokesX) (w : P → D.StokesX) : Prop :=
  ∀ᶠ p in 𝓝 0, ∃ (A : D.Reparam) (ha : A.f = M.phi p),
    (∀ x, 0 < M.J p x) ∧ w p = pullPair ha U

variable {M} {U : D.StokesX} {w : P → D.StokesX}

theorem PairTransport.velocity (h : M.PairTransport U w) (i : Fin d) :
    ∀ᶠ p in 𝓝 0, ⇑(D.componentH1 i (w p).1).val.fst =ᵐ[D.bulk]
      ⇑(D.componentH1 i U.1).val.fst ∘ M.phi p := by
  filter_upwards [h] with p hp
  obtain ⟨A,ha,_,hw⟩ := hp
  rw [hw]
  change ⇑(D.componentH1 i (pullDirichlet ha U.1)).val.fst =ᵐ[D.bulk] _
  rw [pullDirichlet_component,pullH1_fst,← ha]
  exact A.pull_ae _

omit [NeZero d] in
theorem PairTransport.pressure (h : M.PairTransport U w) :
    ∀ᶠ p in 𝓝 0, ⇑(w p).2 =ᵐ[D.bulk] ⇑U.2 ∘ M.phi p := by
  filter_upwards [h] with p hp
  obtain ⟨A,ha,_,hw⟩ := hp
  rw [hw,← ha]
  exact A.pull_ae _

theorem PairTransport.zero (h : M.PairTransport U w) : w 0 = U := by
  refine Prod.ext (D.dirichlet_ext (D.velocity_ext fun i => Lp.ext ?_)) (Lp.ext ?_)
  · have ht := (h.velocity i).self_of_nhds
    simpa [D.componentH1_fst,Function.comp_def,Motion.zero] using ht
  · simpa [Function.comp_def,Motion.zero] using h.pressure.self_of_nhds

variable (M)

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 500000 in
include hg he in
theorem smooth_pair :
    ∃ w : P → D.StokesX, ContDiffAt ℝ ∞ w 0 ∧ M.PairTransport (D.stokesSolve f) w := by
  refine ⟨fun p => (M.saddleForm p).inverse (M.smoothLoad hg p),
    M.inverse_saddle_smooth.clm_apply (M.smoothLoad_smooth hg).contDiffAt,?_⟩
  filter_upwards [M.eventually_reparam,M.eventually_chain,M.eventually_saddle] with p hp hi ht
  obtain ⟨A,ha,hj⟩ := hp
  refine ⟨A,ha,hj,?_⟩
  rw [← M.smooth_solution_pull hg he ha hj hi,ht.inverse_apply_self]

end Motion
end NavierStokes.Domain
