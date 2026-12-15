module

public import NavierStokes.BoundaryLocal.Jet
public import NavierStokes.Stokes.NormalBody
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Time differentiation of a smooth body force with values in Sobolev spaces -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong Pressure

variable {d : ℕ} (D : Domain d) {F : SpaceTime d → Point d}
    (hF : ContDiff ℝ ∞ F) {R : ℝ} {x : Point d} {t : ℝ} {k : ℕ}

def timePartial (F : SpaceTime d → Point d) (p : SpaceTime d) :=
  fderiv ℝ F p ((1:ℝ),0)

theorem timePartial_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (timePartial F) :=
  (h.fderiv_right (by simp : ∞+1 ≤ ∞)).clm_apply contDiff_const

include hF in
theorem JetBound.timePartial (h : JetBound (k+1) F (t,x) R) :
    JetBound k (Linear.timePartial F) (t,x) R := by
  intro j hj
  refine (norm_iteratedFDeriv_clm_apply_const (f := fderiv ℝ F)
    (c := ((1:ℝ),(0:Point d))) ((hF.fderiv_right (by simp : ∞+1 ≤ ∞)).contDiffAt)
    (n := j) (by simp)).trans ?_
  rw [show ‖((1:ℝ),(0:Point d))‖ = 1 by simp [Prod.norm_def],one_mul,
    norm_iteratedFDeriv_fderiv]
  exact h _ (Nat.succ_le_succ hj)

include hF in
theorem JetBound.space (h : JetBound k F (t,x) R) :
    JetBound k (fun y => F (t,y)) x R := by
  intro j hj
  let P := ContinuousLinearMap.inr ℝ ℝ (Point d)
  have hp : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun y => by simp [P,Prod.norm_def]
  let G := fun p : SpaceTime d => F ((t,(0:Point d)) + p)
  have hg : ContDiff ℝ ∞ G := hF.comp (contDiff_const.add contDiff_id)
  have he : (fun y => F (t,y)) = G ∘ P := by ext y; simp [P,G]
  rw [he,P.iteratedFDeriv_comp_right hg _ (by simp : (j : ℕ∞ω) ≤ ∞)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hp)) ?_
  unfold G
  rw [iteratedFDeriv_comp_add_left]
  simpa [P] using h j hj

theorem bodySobolev_derivative (k : ℕ) :
    deriv (bodySobolev D hF k) = bodySobolev D (timePartial_smooth hF) k := by
  funext t
  apply D.vectorSobolevEmbed_injective k
  rw [bodySobolev_apply]
  apply D.velocity_ext
  intro i
  let A := D.componentBulk i ∘L D.vectorSobolevEmbed k
  let g := fun (s : ℝ) (x : Point d) => F (s,x) i
  have hg : ContDiff ℝ ∞ g.uncurry := contDiff_euclidean.mp hF i
  have he : A ∘ bodySobolev D hF k = D.family hg := by
    funext s
    change D.componentBulk i (D.vectorSobolevEmbed k (bodySobolev D hF k s)) = _
    rw [bodySobolev_apply]
    exact Lp.ext ((bodySlice_component_ae D hF i s).trans (D.family_ae hg s).symm)
  have hd := A.hasFDerivAt.comp_hasDerivAt t
    (((bodySobolev_smooth D hF k).differentiable (by simp) t).hasDerivAt)
  rw [he] at hd
  change A (deriv (bodySobolev D hF k) t) = _
  rw [← hd.deriv,deriv]
  apply Lp.ext
  refine (D.family_deriv hg t 1).trans ((Filter.EventuallyEq.of_eq ?_).trans
    (bodySlice_component_ae D (timePartial_smooth hF) i t).symm)
  funext y
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  have h₁ := HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t y)
  have h₂ := ((hF.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt t h₁)
  exact (p.hasFDerivAt.comp_hasDerivAt t h₂).deriv

end NavierStokes.Linear
