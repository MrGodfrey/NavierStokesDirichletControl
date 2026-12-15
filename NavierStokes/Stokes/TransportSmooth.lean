module

public import NavierStokes.Stokes.TransportOrbit
public import NavierStokes.Stokes.NormalOrbit
public import NavierStokes.Stokes.NormalWeak

/-! # Full regularity for smooth body forces in the Dirichlet Stokes problem -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)
  {f : D.Velocity} {g : Fin d → Point d → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
  (he : ∀ i, ⇑(D.componentBulk i f) =ᵐ[D.bulk] g i)

include hg he

theorem stokes_velocity_orbit (i : Fin d) :
    D.SmoothOrbit (D.componentH1 i (D.stokesSolve f).1) := by
  intro P _ _ M
  obtain ⟨w,hw,ht⟩ := M.smooth_pair hg he
  let L := D.componentH1L i ∘L D.stokesVelocity
  exact ⟨L ∘ w,L.contDiff.contDiffAt.comp 0 hw,ht.velocity i⟩

theorem stokes_pressure_orbit : D.SmoothPressureOrbit (D.stokesSolve f).2 := by
  intro P _ _ M
  obtain ⟨w,hw,ht⟩ := M.smooth_pair hg he
  exact ⟨D.stokesPressure ∘ w,D.stokesPressure.contDiff.contDiffAt.comp 0 hw,ht.pressure⟩

theorem stokesSolve_all :
    (∀ i, D.HasAllGrad (D.componentBulk i (D.stokesSolve f).1.val.fst)) ∧
      D.HasAllGrad (D.stokesSolve f).2 :=
  D.stokes_all _ _ f (D.stokesSolve_divergence f) (D.stokesSolve_weak f)
    (fun i => hasAllGrad_of_smooth (hg i) (he i))
    (fun n i => SmoothOrbit.tGrad (D.stokes_velocity_orbit hg he i) (n+1))
    (fun n => SmoothPressureOrbit.pGrad (D.stokes_pressure_orbit hg he) (n+1))

theorem stokesSolve_smoothOn :
    (∀ i, ∃ u : Point d → ℝ, ContDiffOn ℝ ∞ u (closure D.carrier) ∧
      u =ᵐ[D.bulk] D.componentBulk i (D.stokesSolve f).1.val.fst) ∧
    ∃ p : Point d → ℝ, ContDiffOn ℝ ∞ p (closure D.carrier) ∧
      p =ᵐ[D.bulk] (D.stokesSolve f).2 := by
  obtain ⟨hu,hp⟩ := D.stokesSolve_all hg he
  exact ⟨fun i => ⟨_,(hu i).highRep_smoothOn⟩,_,hp.highRep_smoothOn⟩

end NavierStokes.Domain
