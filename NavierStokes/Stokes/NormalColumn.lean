module

public import NavierStokes.Stokes.TransportLoad
public import NavierStokes.Spaces.HighComponent
import Mathlib.Tactic.Abel

/-!
# Integrating the last derivative of the Stokes load by parts

The test field has zero trace, so the derivative of the scalar load
can be transferred to the weighted test even in a transverse direction.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) [NeZero d]

theorem column_parts (i j : Fin d) {F : Point d → ℝ}
    (hF : ContDiff ℝ ∞ F) {b r : D.Bulk ℝ}
    (hb : ⇑b =ᵐ[D.bulk] F)
    (hr : ⇑r =ᵐ[D.bulk] fun x => fderiv ℝ F x (axis j)) (z : D.H10Graph) :
    ⟪b,(D.componentH1 i z).val.snd j⟫ + ⟪r,(D.componentH1 i z).val.fst⟫ = 0 := by
  have he := Gauss.coord_formula D D.directionLaw hF (D.h10Graph_hasGrad z)
    (D.h10Graph_h10 z).zero_trace j i
  have h0 : (∫ x, F x * ⟪D.normal x,axis j⟫ * (0 : D.Wall (Point d)) x i ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (Point d) 2 D.surface] with x hx
    rw [hx,Pi.zero_apply,PiLp.zero_apply,mul_zero]
    rfl
  have h := (mul_eq_zero.mp (he.symm.trans h0)).resolve_left
    (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) h
  · rw [D.componentH1_snd,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [D.componentBulk_ae i (z.val.snd j),hb] with x hx hy
    simp [hx,hy,mul_comm]
  · rw [D.componentH1_fst,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [D.componentBulk_ae i z.val.fst,hr] with x hx hy
    simp [hx,hy,mul_comm]

open High

theorem weighted_column_limit (i j : Fin d) {a : Point d → ℝ} (ha : ContDiff ℝ ∞ a)
    {g : ℕ → Point d → ℝ} (hg : ∀ m, ContDiff ℝ ∞ (g m))
    {b : ℕ → D.Bulk ℝ} {u : D.Bulk ℝ} (hb : Tendsto b atTop (𝓝 u))
    (he : ∀ m, ⇑(b m) =ᵐ[D.bulk] g m)
    {r : ℕ → D.Bulk ℝ}
    (hr : ∀ m, ⇑(r m) =ᵐ[D.bulk] fun x => a x * fderiv ℝ (g m) x (axis j)) :
    ∃ z, Tendsto (fun m => D.columnLoad i (r m)) atTop (𝓝 z) := by
  let A : Coeff d := ⟨a,ha⟩
  let B := Stress.Smooth.D (axis j) A
  let L : D.Bulk ℝ →L[ℝ] D.StokesX →L[ℝ] ℝ := (innerSL ℝ).bilinearComp (coeffL2 D A)
    (D.projD j ∘L D.scalarDeriv ∘L D.componentH1L i ∘L D.stokesVelocity)
  let T := -(L + D.columnLoad i ∘L coeffL2 D B)
  refine ⟨T u,((T.continuous.tendsto u).comp hb).congr fun m => ?_⟩
  have h1 : ⇑(coeffL2 D A (b m)) =ᵐ[D.bulk] fun x => a x * g m x := by
    refine (coeffL2_ae A _).trans ?_
    filter_upwards [he m] with x hx
    rw [hx]
  have h2 : ⇑(r m + coeffL2 D B (b m)) =ᵐ[D.bulk]
      fun x => fderiv ℝ (fun y => a y * g m y) x (axis j) := by
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [hr m,coeffL2_ae B (b m),he m] with x hx hy hz
    rw [Pi.add_apply,hx,hy,hz,fderiv_fun_mul (ha.differentiable (by simp) x)
      ((hg m).differentiable (by simp) x),add_apply,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul,mul_comm (g m x)]
    rfl
  apply ContinuousLinearMap.ext
  intro Z
  have h := D.column_parts i j (ha.mul (hg m)) h1 h2 Z.1
  rw [inner_add_left,add_comm ⟪r m,_⟫,← add_assoc] at h
  exact (neg_eq_iff_add_eq_zero.mpr h)

end NavierStokes.Domain
