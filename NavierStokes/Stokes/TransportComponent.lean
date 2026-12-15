module

public import NavierStokes.Stokes.SaddleLoad
public import NavierStokes.Spaces.HighComponent

/-! # Componentwise jets and scalar reductions of the two Stokes pairings -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def scalarColumn (i : Fin d) : D.Derivs (Point d) →L[ℝ] D.Derivs ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => D.Bulk ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j => D.componentBulk i ∘L PiLp.proj 2 (fun _ => D.Velocity) j

def componentJet (i : Fin d) : D.Jet (Point d) →L[ℝ] D.Jet ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (D.Bulk ℝ) (D.Derivs ℝ)).symm.toContinuousLinearMap ∘L
    ((D.componentBulk i ∘L WithLp.fstL 2 ℝ D.Velocity (D.Derivs (Point d))).prod
      (D.scalarColumn i ∘L WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))))

def componentH1L (i : Fin d) : D.H10Graph →L[ℝ] D.ScalarH1 :=
  (D.componentJet i ∘L D.H10Graph.subtypeL).codRestrict _
    fun u => (D.componentH1 i u).property

theorem componentH1L_apply (i : Fin d) (u : D.H10Graph) :
    D.componentH1L i u = D.componentH1 i u := rfl

theorem componentJet_represents (i : Fin d) {z : D.Jet (Point d)} {f : Point d → Point d}
    (hf : D.Represents z f) : D.Represents (D.componentJet i z) (fun x => f x i) := by
  let e := EuclideanSpace.proj (𝕜 := ℝ) i
  refine ⟨e.contDiff.comp hf.1,(D.componentBulk_ae i z.fst).trans ?_,fun j => ?_⟩
  · exact hf.2.1.fun_comp e
  · refine (D.componentBulk_ae i (z.snd j)).trans ?_
    filter_upwards [hf.2.2 j] with x hx
    change z.snd j x i = fderiv ℝ (e ∘ f) x (axis j)
    rw [hx,fderiv_comp x e.differentiableAt (hf.1.differentiable (by simp) x),e.fderiv]
    rfl

theorem velocity_inner_components (u v : D.Velocity) :
    ⟪u,v⟫ = ∑ i, ⟪D.componentBulk i u,D.componentBulk i v⟫ := by
  simp_rw [L2.inner_def]
  have hi (i) : Integrable (fun x => ⟪D.componentBulk i u x,D.componentBulk i v x⟫) D.bulk := by
    simp only [RCLike.inner_apply,conj_trivial]
    exact (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [eventually_all.mpr (fun i => D.componentBulk_ae i u),
    eventually_all.mpr (fun i => D.componentBulk_ae i v)] with x hu hv
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [hu i,hv i]

theorem derivs_inner_columns (g h : D.Derivs (Point d)) :
    ⟪g,h⟫ = ∑ i, ⟪D.scalarColumn i g,D.scalarColumn i h⟫ := by
  simp_rw [PiLp.inner_apply,D.velocity_inner_components]
  rw [Finset.sum_comm]
  rfl

theorem traceDerivs_eq_sum (g : D.Derivs (Point d)) :
    D.traceDerivs g = ∑ i, D.scalarColumn i g i := by
  rw [traceDerivs,sum_apply]
  rfl

theorem component_vectorize (g : D.Derivs ℝ) (i : Fin d) :
    D.componentBulk i (D.vectorize g) = g i := by
  apply Lp.ext
  refine (D.componentBulk_ae i _).trans ?_
  filter_upwards [D.vectorize_ae g] with x hx using hx i

theorem velocity_ext {u v : D.Velocity} (h : ∀ i, D.componentBulk i u = D.componentBulk i v) :
    u = v := by
  apply Lp.ext
  filter_upwards [eventually_all.mpr (fun i => D.componentBulk_ae i u),
    eventually_all.mpr (fun i => D.componentBulk_ae i v)] with x hu hv
  exact PiLp.ext fun i => by rw [← hu i,h, hv i]

theorem jet_ext_components {z w : D.Jet (Point d)}
    (h : ∀ i, D.componentJet i z = D.componentJet i w) : z = w := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (D.velocity_ext fun i => congrArg WithLp.fst (h i))
    (PiLp.ext fun j => D.velocity_ext fun i => congrArg (fun a : D.Jet ℝ => WithLp.snd a j) (h i))

end NavierStokes.Domain
