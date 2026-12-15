module

public import NavierStokes.Stokes.NormalHigher
public import NavierStokes.Stokes.TransportComponent

/-! # Coordinate test jets for the weak Stokes system -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Distributions ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def axisBulk (i : Fin d) : D.Bulk ℝ →L[ℝ] D.Velocity :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)).compLpL 2 D.bulk

theorem axisBulk_ae (i : Fin d) (u : D.Bulk ℝ) :
    ⇑(D.axisBulk i u) =ᵐ[D.bulk] fun x => u x • axis i :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)).coeFn_compLp _

theorem component_axisBulk (i j : Fin d) (u : D.Bulk ℝ) :
    D.componentBulk j (D.axisBulk i u) = if j = i then u else 0 := by
  apply Lp.ext
  refine (D.componentBulk_ae j _).trans ?_
  filter_upwards [D.axisBulk_ae i u,Lp.coeFn_zero ℝ 2 D.bulk] with x hx hz
  by_cases h : j = i
  · simp [hx,h,axis]
  · simp [hx,h,axis]
    exact hz.symm

theorem axisBulk_inner (i : Fin d) (u : D.Velocity) (v : D.Bulk ℝ) :
    ⟪u,D.axisBulk i v⟫ = ⟪D.componentBulk i u,v⟫ := by
  rw [D.velocity_inner_components]
  simp [D.component_axisBulk,apply_ite]

/-- The compactly supported test field with a single nonzero component. -/
def testAxis (i : Fin d) (φ : 𝓓(D.region, ℝ)) : D.H10Graph := by
  let e := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)
  let z : D.Jet (Point d) := WithLp.toLp 2 (D.axisBulk i (D.testScalar φ),
    WithLp.toLp 2 fun j => D.axisBulk i (D.testScalar (D.testPartial j φ)))
  have hr : D.Represents z (e ∘ φ) := by
    refine ⟨e.contDiff.comp φ.contDiff,(D.axisBulk_ae i _).trans
      ((D.testScalar_ae φ).fun_comp e),fun j => (D.axisBulk_ae i _).trans ?_⟩
    filter_upwards [D.testScalar_ae (D.testPartial j φ)] with x hx
    rw [hx,fderiv_comp x e.differentiableAt (φ.contDiff.differentiable (by simp) x),
      e.fderiv,testPartial,TestFunction.lineDerivCLM_apply_of_le le_top,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rfl
  have hc : z ∈ D.compactJets (Point d) := by
    refine ⟨e ∘ φ,hr,?_,?_⟩
    · exact φ.hasCompactSupport.smul_right
    · exact (tsupport_smul_subset_left φ (fun _ => axis i)).trans φ.tsupport_subset
  exact ⟨z,subset_closure hc⟩

theorem testAxis_trace (i : Fin d) (φ : 𝓓(D.region, ℝ)) :
    D.traceDerivs (D.testAxis i φ).val.snd = D.testScalar (D.testPartial i φ) := by
  rw [D.traceDerivs_eq_sum]
  change (∑ j, D.componentBulk j (D.axisBulk i (D.testScalar (D.testPartial j φ)))) = _
  simp [D.component_axisBulk]

theorem testAxis_inner (i : Fin d) (φ : 𝓓(D.region, ℝ)) (u : D.Velocity) :
    ⟪u,(D.testAxis i φ).val.fst⟫ = D.toDistribution (D.componentBulk i u) φ :=
  (D.axisBulk_inner i u (D.testScalar φ)).trans (D.testScalar_inner _ _)

theorem testAxis_parts (i : Fin d) (φ : 𝓓(D.region, ℝ)) (u : D.H10Graph) :
    ⟪u.val.snd,(D.testAxis i φ).val.snd⟫ =
      -D.toDistribution (D.componentBulk i u.val.fst) (D.testLaplace φ) := by
  refine Eq.trans ?_ (D.scalar_parts (D.componentH1 i u) φ)
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => D.axisBulk_inner i _ (D.testScalar (D.testPartial j φ))

end NavierStokes.Domain
