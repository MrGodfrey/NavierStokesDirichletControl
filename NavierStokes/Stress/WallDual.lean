module

public import NavierStokes.Stress.JetMoment
public import NavierStokes.Stokes.NormalBoundary

/-!
# The Neumann wall gradient on volume L²

Closed lifting of the Neumann derivative into the first-order graph gives
a bounded map into surface L². Thus a separating wall functional has a
volume L² representative. No differentiability of this representative is
needed at the boundary.
-/

@[expose] public section

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} [NeZero d] (D : Domain d)

abbrev WaveTraceSpace := Fin d → D.Wall ℝ

theorem neumann_component_lift (i : Fin d) :
    ∃ L : D.Bulk ℝ →L[ℝ] D.ScalarH1, ∀ f, (L f).val.fst = (D.neumann f).val.snd i := by
  let A := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => D.Bulk ℝ) i) ∘L D.scalarDeriv ∘L D.neumann
  exact High.closed_lift D.scalarEmbed (fun _ _ h => scalarH1_ext h) A (fun f =>
    D.neumann_hasTwoGrad f i)

def neumannWall : D.Bulk ℝ →L[ℝ] D.WaveTraceSpace :=
  ContinuousLinearMap.pi fun i => D.traceMap ℝ ∘L (D.neumann_component_lift i).choose

theorem neumannWall_trace (f : D.Bulk ℝ) (i : Fin d) :
    D.HasTrace ((D.neumann f).val.snd i) (D.neumannWall f i) := by
  rw [← (D.neumann_component_lift i).choose_spec f]
  exact hasTrace_traceMap _

theorem neumannWall_ae {f : D.Bulk ℝ} (hf : D.HasAllGrad (D.neumann f).val.fst)
    (i : Fin d) :
    ⇑(D.neumannWall f i) =ᵐ[D.surface] fun x =>
      fderivWithin ℝ (D.highRep (D.neumann f).val.fst) (closure D.carrier) x (axis i) := by
  obtain ⟨g,he,hg⟩ := hf
  have hq : D.HasGrad (g []) (D.neumann f).val.snd := by
    rw [he]; exact (D.neumann f).property
  have hi : (D.neumann f).val.snd i = g [i] := by rw [hq.unique (hg [])]
  have ht := D.neumannWall_trace f i
  rw [hi] at ht
  have hall : D.HasAllGrad (g [i]) :=
    ⟨fun l => g (l ++ [i]),rfl,fun l => hg (l ++ [i])⟩
  filter_upwards [hall.trace ht,D.ae_boundary] with x hx hy
  rw [hx,← he,hg.highRep_axis [] (frontier_subset_closure hy) i]

theorem neumannWall_test (φ : 𝓓(D.region, ℝ)) (i : Fin d) :
    ⇑(D.neumannWall (D.testScalar φ) i) =ᵐ[D.surface] fun x => D.testVelocity φ x i := by
  filter_upwards [D.neumannWall_ae (D.neumann_all φ.contDiff (D.testScalar_ae φ)) i] with x hx
  rw [hx,← inner_gradientWithin_left]
  simp [axis,EuclideanSpace.inner_single_right,testVelocity,testPotential,-inner_gradientWithin_left]

theorem neumannWall_lap {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hw : ∀ x ∈ frontier D.carrier, fderiv ℝ g x (D.normal x) = 0)
    (i : Fin d) :
    ⇑(D.neumannWall (D.ambient (Potential.lap g)) i) =ᵐ[D.surface]
      fun x => fderiv ℝ g x (axis i) := by
  have h := D.ambient_ae (lap_smooth hg)
  obtain ⟨_,c,he⟩ := D.neumann_ambient hg hw h
  filter_upwards [D.neumannWall_ae (D.neumann_all (lap_smooth hg) h) i,D.ae_boundary] with x hx hy
  have hd := hg.differentiable (by simp) x
  have hm := frontier_subset_closure hy
  rw [hx,fderivWithin_congr' he hm,
    fderivWithin_eq_fderiv (D.uniqueDiffOn_closure _ hm) (hd.sub_const c),
    (hd.hasFDerivAt.sub_const c).fderiv]

def wallDual (L : StrongDual ℝ D.WaveTraceSpace) : D.Bulk ℝ :=
  (toDual ℝ _).symm (L.comp D.neumannWall)

theorem wallDual_apply (L : StrongDual ℝ D.WaveTraceSpace) (f : D.Bulk ℝ) :
    ⟪D.wallDual L,f⟫ = L (D.neumannWall f) := toDual_symm_apply

theorem wallDual_test (L : StrongDual ℝ D.WaveTraceSpace) (φ : 𝓓(D.region, ℝ)) :
    D.toDistribution (D.wallDual L) φ = L (D.neumannWall (D.testScalar φ)) := by
  rw [← D.testScalar_inner,D.wallDual_apply]

theorem wallDual_harmonic (L : StrongDual ℝ D.WaveTraceSpace) (φ : 𝓓(D.region, ℝ)) :
    D.toDistribution (D.wallDual L) (testLaplacian φ) = 0 := by
  have he : ⇑(testLaplacian φ) = Potential.lap φ := by
    funext x
    simp only [testLaplacian,sum_apply,partialTest_coe,Potential.lap,dir]
    rfl
  have hz (x) (hx : x ∈ frontier D.carrier) : fderiv ℝ φ x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hx.2 (D.isOpen.interior_eq.symm ▸ φ.tsupport_subset h))
  have hw (x) (hx : x ∈ frontier D.carrier) : fderiv ℝ φ x (D.normal x) = 0 := by
    rw [hz x hx];rfl
  rw [D.wallDual_test,← D.ambient_test,he]
  suffices h : D.neumannWall (D.ambient (Potential.lap φ)) = 0 by rw [h,map_zero]
  funext i
  apply Lp.ext
  refine (D.neumannWall_lap φ.contDiff hw i).trans (EventuallyEq.trans ?_
    (Lp.coeFn_zero ℝ 2 D.surface).symm)
  filter_upwards [D.ae_boundary] with x hx
  rw [hz x hx];rfl

end NavierStokes.Domain
