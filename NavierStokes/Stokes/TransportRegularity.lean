module

public import NavierStokes.Stokes.TransportExtension
public import NavierStokes.Stokes.TransportSmooth

/-! # H² velocity and H¹ pressure for arbitrary L² body force -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

open High

variable {d : ℕ} [NeZero d] (D : Domain d)

theorem stokesSolve_tGrad (f : D.Velocity) (i : Fin d) :
    D.TGrad 1 (D.componentH1 i (D.stokesSolve f).1) := by
  intro X hs ht
  obtain ⟨M,v,hv⟩ := D.exists_motion hs ht
  refine ⟨D.componentH1 i (M.motion.diffSolve v f).1,?_,trivial⟩
  rw [M.motion.diffSolve_velocity]
  exact M.motion.along_tangent v _ hv

theorem stokesSolve_pGrad (f : D.Velocity) :
    PGrad 1 (ofL2 D (D.stokesSolve f).2) := by
  refine ⟨reg_ofL2 _,fun a ha => ?_⟩
  obtain ⟨M,v,hv⟩ := D.exists_motion (vector_smooth a) ha.inner
  rw [M.motion.pressure_along v a hv _ _ (M.motion.diffSolve_pressure v f)]
  exact reg_ofL2 _

theorem stokesSolve_h2 (f : D.Velocity) :
    (∀ j, D.H1 ((D.stokesSolve f).1.val.snd j)) ∧ D.H1 (D.stokesSolve f).2 :=
  D.stokes_h2 _ _ f (D.stokesSolve_divergence f) (D.stokesSolve_weak f)
    (D.stokesSolve_tGrad f) (D.stokesSolve_pGrad f)

theorem stokes_velocity_h2 (f : D.Velocity) (v : D.VGraph)
    (hv : ∀ z : D.VGraph, ⟪v.val.snd,z.val.snd⟫ = ⟪f,z.val.fst⟫) (j : Fin d) :
    D.H1 (v.val.snd j) := by
  have he := (D.stokesSolve_h2 f).1 j
  rw [D.stokesSolve_of_test f v hv] at he
  exact he

end NavierStokes.Domain
