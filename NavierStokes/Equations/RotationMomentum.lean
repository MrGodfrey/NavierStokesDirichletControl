module

public import NavierStokes.Equations.RotationTest
import Mathlib.Tactic.Ring

/-! Covariance of both levels of the distributional momentum identity. -/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff

namespace NavierStokes

noncomputable section

variable {d : ℕ} {D E : Domain d} {R : Point d ≃ₗᵢ[ℝ] Point d}

namespace Turns

variable (h : Turns D E R)

open Domain
variable {a b : ℝ}

def force (R : Point d ≃ₗᵢ[ℝ] Point d) (f : Force d) : Force d :=
  fun z => R (f (cylinderMap R.symm z))

theorem force_image (R : Point d ≃ₗᵢ[ℝ] Point d) (f : Force d) (t : ℝ) (x : Point d) :
    force R f (t,R x) = R (f (t,x)) := by
  change R (f (t,R.symm (R x))) = _
  rw [R.symm_apply_apply]

theorem directional (φ : D.Test a b) (z : SpaceTime d) (v : Point d) :
    (∑ i, v i * dx i φ z) = fderiv ℝ ⇑φ z (0,v) := by
  have he : ((0 : ℝ),v) = ∑ i, v i • ((0 : ℝ),axis i) := by
    apply Prod.ext
    · rw [Prod.fst_sum]; simp
    · simp only [Prod.snd_sum,Prod.smul_snd,Domain.sum_axis]
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dx,TestFunction.lineDerivCLM_apply_of_le le_top,
    (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv,map_smul,smul_eq_mul]

theorem tested_factor (u : D.Path) (f : Force d) (i : Fin d) (φ : D.Test a b)
    (t : ℝ) (x : Point d) :
    tested u f i φ t x = u t x i * (-dt φ (t,x) - fderiv ℝ ⇑φ (t,x) (0,u t x) -
      lap φ (t,x)) - f (t,x) i * φ (t,x) := by
  rw [← directional]
  simp only [tested,mul_assoc,← Finset.mul_sum]
  ring

theorem tested_image (u : D.Path) (f : Force d) (i : Fin d) (φ : E.Test a b) (t : ℝ) :
    ∀ᵐ x ∂D.bulk, tested (h.velocity ∘ u) (force R f) i φ t (R x) =
      ∑ j, R (axis j) i * tested u f j (h.pull φ) t x := by
  filter_upwards [h.velocity_image (u t)] with x hx
  simp only [tested_factor,Function.comp_apply,hx,force_image,← h.pull_dt,← h.pull_lap,
    h.pull_deriv,h.pull_apply]
  change R (u t x) i * (-dt φ (t,R x) - fderiv ℝ ⇑φ (t,R x) (0,R (u t x)) -
      lap φ (t,R x)) - R (f (t,x)) i * φ (t,R x) =
    ∑ j, R (axis j) i * (u t x j * (-dt φ (t,R x) -
      fderiv ℝ ⇑φ (t,R x) (0,R (u t x)) - lap φ (t,R x)) - f (t,x) j * φ (t,R x))
  rw [coord R (u t x),coord R (f (t,x))]
  simp only [mul_sub,Finset.sum_mul,Finset.sum_sub_distrib,mul_assoc]

theorem momentum {u : D.Path} {f : Force d} {p : D.Pressure a b} (hu : Momentum u f p) :
    Momentum (h.velocity ∘ u) (force R f) (h.pressure p) := by
  intro i φ
  let A (j : Fin d) := tested u f j (h.pull φ)
  let B := tested (h.velocity ∘ u) (force R f) i φ
  let c (j : Fin d) := R (axis j) i
  have hs : ∀ᵐ t ∂timeMeasure a b, ∀ j, Integrable (fun x => c j * A j t x) D.bulk :=
    ae_all_iff.mpr (fun j => (hu j (h.pull φ)).1.mono fun t ht => ht.const_mul (c j))
  have hm : ∀ j, Integrable (fun t => c j * ∫ x, A j t x ∂D.bulk) (timeMeasure a b) :=
    fun j => (hu j (h.pull φ)).2.1.const_mul _
  have he : (fun t => ∫ y, B t y ∂E.bulk) =ᵐ[timeMeasure a b]
      fun t => ∑ j, c j * ∫ x, A j t x ∂D.bulk := by
    filter_upwards [hs] with t ht
    rw [← h.measure.integral_comp R.toHomeomorph.measurableEmbedding]
    refine (integral_congr_ae (h.tested_image u f i φ t)).trans ?_
    rw [integral_finsetSum _ (fun j _ => ht j)]
    simp only [integral_const_mul]
  refine ⟨?_,(integrable_finsetSum _ (fun j _ => hm j)).congr he.symm,?_⟩
  · filter_upwards [hs] with t ht
    apply (h.measure.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mp
    exact (integrable_finsetSum Finset.univ (fun j _ => ht j)).congr (Filter.EventuallyEq.symm (h.tested_image u f i φ t))
  · rw [integral_congr_ae he,integral_finsetSum _ (fun j _ => hm j),pressure_dx]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    exact congrArg (c j * ·) (hu j (h.pull φ)).2.2

end Turns
end
end NavierStokes
