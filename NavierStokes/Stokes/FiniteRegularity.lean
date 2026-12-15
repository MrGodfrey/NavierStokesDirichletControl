module

public import NavierStokes.Stokes.FiniteOrbit

/-! # Finite-order Dirichlet Stokes regularity on a bounded smooth domain -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter NavierStokes.Stress
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

open High

variable {d : ℕ} [NeZero d] (D : Domain d) (k : ℕ)

theorem stokes_sobolev_tangential (z : D.vectorSobolev k) :
    (∀ i, D.TGrad (k+1) (D.componentH1 i (D.stokesSolve (D.vectorSobolevEmbed k z)).1)) ∧
    PGrad (k+1) (ofL2 D (D.stokesSolve (D.vectorSobolevEmbed k z)).2) := by
  obtain ⟨A,hA,hs⟩ := D.vectorSobolev_density k z
  choose b hb he using hs
  let g (m : ℕ) (i : Fin d) : Coeff d := ⟨b m i,hb m i⟩
  let f := D.vectorSobolevEmbed k ∘ A
  have hw (i : Fin d) : D.WordLimit k (fun m => g m i) := by
    apply D.wordLimit_of_sobolev (tendsto_pi_nhds.mp hA i)
    intro m
    exact (D.component_vectorSobolevEmbed k (A m) i) ▸ he m i
  have hr (m i) : ⇑(D.componentBulk i (f m)) =ᵐ[D.bulk] (g m i).val := he m i
  have ht : Tendsto (D.stokesSolve ∘ f) atTop (𝓝 (D.stokesSolve (D.vectorSobolevEmbed k z))) :=
    (D.stokesSolve.continuous.tendsto _).comp ((D.vectorSobolevEmbed k).continuous.tendsto _
      |>.comp hA)
  constructor
  · intro i
    let L := D.componentH1L i ∘L D.stokesVelocity
    have ho : D.VelocityJetOrbit (k+1) (L ∘ D.stokesSolve ∘ f) := by
      intro P _ _ M
      obtain ⟨w,hc,hp⟩ := M.solution_jets hw hr
      exact ⟨_,hc.postcomp L,fun m => (hp m).velocity i⟩
    exact VelocityJetOrbit.tGrad ho ((L.continuous.tendsto _).comp ht)
  · have ho : D.PressureJetOrbit (k+1) (D.stokesPressure ∘ D.stokesSolve ∘ f) := by
      intro P _ _ M
      obtain ⟨w,hc,hp⟩ := M.solution_jets hw hr
      exact ⟨_,hc.postcomp D.stokesPressure,fun m => (hp m).pressure⟩
    exact PressureJetOrbit.pGrad ho ((D.stokesPressure.continuous.tendsto _).comp ht)

theorem stokesSolve_reg (f : D.Velocity)
    (hf : ∀ i, Reg k (ofL2 D (D.componentBulk i f))) :
    (∀ i, Reg (k+2) (ofL2 D (D.componentBulk i (D.stokesSolve f).1.val.fst))) ∧
      Reg (k+1) (ofL2 D (D.stokesSolve f).2) := by
  obtain ⟨z,rfl⟩ := (D.vectorSobolev_range k f).mpr hf
  obtain ⟨ht,hp⟩ := D.stokes_sobolev_tangential k z
  exact D.stokes_reg _ _ _ (D.stokesSolve_divergence _) (D.stokesSolve_weak _) k hf ht hp

theorem stokes_velocity_reg (f : D.Velocity) (v : D.VGraph)
    (hv : ∀ z : D.VGraph, ⟪v.val.snd,z.val.snd⟫ = ⟪f,z.val.fst⟫)
    (hf : ∀ i, Reg k (ofL2 D (D.componentBulk i f))) (i : Fin d) :
    Reg (k+2) (ofL2 D (D.componentBulk i v.val.fst)) := by
  have he := (D.stokesSolve_reg k f hf).1 i
  rw [D.stokesSolve_of_test f v hv] at he
  exact he

end NavierStokes.Domain
