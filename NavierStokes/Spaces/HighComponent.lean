module

public import NavierStokes.Stokes.PressureDiv
public import NavierStokes.Spaces.HighHessian

/-! Scalar coordinate projections on the Dirichlet graph. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Distributions

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def componentBulk (i : Fin d) : D.Velocity →L[ℝ] D.Bulk ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 D.bulk

theorem componentBulk_ae (i : Fin d) (u : D.Velocity) :
    ⇑(D.componentBulk i u) =ᵐ[D.bulk] fun x => u x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp u

theorem componentDistribution (i : Fin d) (u : D.Velocity) (φ : 𝓓(D.region, ℝ)) :
    D.toDistribution (D.componentBulk i u) φ = (D.toDistribution u φ) i := by
  let a := EuclideanSpace.proj (𝕜 := ℝ) i
  change _ = a (D.toDistribution u φ)
  rw [← D.testPairing_apply,← D.testPairing_apply,D.testPairing_integral,
    D.testPairing_integral,← a.integral_comp_comm (φ := fun x => φ x • u x)
      (memLp_one_iff_integrable.mp ((D.test_memLp φ).smul (Lp.memLp u)))]
  apply integral_congr_ae
  filter_upwards [D.componentBulk_ae i u] with x hx
  rw [map_smul,hx]
  rfl

theorem component_hasGrad (i : Fin d) {u : D.Velocity} {g : D.Derivs (Point d)}
    (h : D.HasGrad u g) :
    D.HasGrad (D.componentBulk i u) (WithLp.toLp 2 fun j => D.componentBulk i (g j)) := by
  intro j
  ext φ
  change Distribution.lineDerivCLM (axis j) (D.toDistribution (D.componentBulk i u)) φ =
    D.toDistribution (D.componentBulk i (g j)) φ
  rw [Distribution.lineDerivCLM_apply,D.componentDistribution,D.componentDistribution,← h j,
    Distribution.lineDerivCLM_apply,PiLp.neg_apply]

def componentH1 (i : Fin d) (u : D.H10Graph) : D.ScalarH1 :=
  ⟨WithLp.toLp 2 (D.componentBulk i u.val.fst,
    WithLp.toLp 2 fun j => D.componentBulk i (u.val.snd j)),
    D.component_hasGrad i (D.h10Graph_hasGrad u)⟩

theorem componentH1_fst (i : Fin d) (u : D.H10Graph) :
    (D.componentH1 i u).val.fst = D.componentBulk i u.val.fst := rfl

theorem componentH1_snd (i : Fin d) (u : D.H10Graph) (j : Fin d) :
    (D.componentH1 i u).val.snd j = D.componentBulk i (u.val.snd j) := rfl

end NavierStokes.Domain
