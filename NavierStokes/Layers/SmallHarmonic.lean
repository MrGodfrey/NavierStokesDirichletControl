module

public import NavierStokes.Layers.SmallWave
public import NavierStokes.Spaces.Whitney
import Mathlib.Tactic.Module

/-! # The vector Laplacian of a divergence-free gradient -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x : Point d} {A : Point d → Point d} {p : Point d → ℝ}

private theorem deriv_pair (hA : ContDiff ℝ ∞ A) (x u v w : Point d) :
    fderiv ℝ (fun y => ⟪fderiv ℝ A y v,w⟫) x u =
      ⟪fderiv ℝ (fderiv ℝ A) x u v,w⟫ := by
  have hd := (hA.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he : DifferentiableAt ℝ (fun y => fderiv ℝ A y v) x :=
    hd.clm_apply (differentiableAt_const _)
  rw [fderiv_inner_apply ℝ he (differentiableAt_const _),fderiv_clm_apply hd
    (differentiableAt_const _)]
  simp

theorem laplace_of_gradient (hA : ContDiff ℝ ∞ A) (hp : ContDiff ℝ ∞ p)
    (hg : EqOn (gradient p) A D.carrier)
    (hd : ∀ y ∈ D.carrier, Piola.div A y = 0) (hx : x ∈ D.carrier) :
    D.vectorLaplace A x = 0 := by
  have ha := (hA.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have htr := (Piola.tr (d := d)).toContinuousLinearMap.hasFDerivAt.comp x ha.hasFDerivAt
  have he : ((Piola.tr (d := d)).toContinuousLinearMap ∘ fderiv ℝ A) =ᶠ[𝓝 x] fun _ => 0 :=
    (D.isOpen.eventually_mem hx).mono fun _ hy => hd _ hy
  have hs (v w : Point d) : (fun y => ⟪fderiv ℝ A y v,w⟫) =ᶠ[𝓝 x]
      fun y => ⟪fderiv ℝ A y w,v⟫ := by
    filter_upwards [D.isOpen.eventually_mem hx] with y hy
    have h : gradient p =ᶠ[𝓝 y] A := (D.isOpen.eventually_mem hy).mono fun _ hz => hg hz
    rw [← h.fderiv_eq,← gradient_adjoint hp.contDiffAt,ContinuousLinearMap.adjoint_inner_left,
      gradient_adjoint hp.contDiffAt,real_inner_comm]
  apply ext_inner_right ℝ
  intro v
  have h := DFunLike.congr_fun (htr.fderiv.symm.trans he.fderiv_eq) v
  rw [fderiv_fun_const,Pi.zero_apply,zero_apply,ContinuousLinearMap.comp_apply] at h
  change Piola.tr (fderiv ℝ (fderiv ℝ A) x v) = 0 at h
  rw [Piola.tr_eq_sum] at h
  rw [D.vectorLaplace_eq _ hx,sum_inner,inner_zero_left,← h]
  apply Finset.sum_congr rfl
  intro i _
  have h' := DFunLike.congr_fun ((hs (axis i) v).fderiv_eq (𝕜 := ℝ)) (axis i)
  rw [deriv_pair hA,deriv_pair hA,(hA.contDiffAt.isSymmSndFDerivAt (by simp)).eq (axis i) v,
    TubeWidth.axis_inner] at h'
  rw [fderiv_clm_apply ha (differentiableAt_const _)]
  simpa using h'

theorem surfaceDiv_integral_zero [NeZero d] (hA : ContDiff ℝ ∞ A)
    (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y,A y⟫ = 0) :
    (∫ y, D.surfaceDiv A y ∂D.surface) = 0 := by
  let P : D.TailProfile := {
    field := fun _ _ => 0
    tail := fun _ => A
    smooth := contDiff_const
    regular := hA.comp contDiff_snd
    tangent := by simp
    tail_tangent := fun _ _ => ht
    radial := fun z _ y _ => by rw [neg_zero]; exact hasDerivAt_const z (A y) }
  exact P.integral_Q_zero

end NavierStokes.Domain
