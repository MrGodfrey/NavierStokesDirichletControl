module

public import NavierStokes.Stress.SpinGreen
import Mathlib.Tactic.Ring

/-! # Tangent rigid motions act skew-symmetrically on the wall -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Stress.External.Rigid

open Domain NavierStokes.Potential

variable {D : Domain 3} (p : Point 3) {f g : Point 3 → ℝ}

theorem field_regular : ContDiff ℝ ∞ (field p) :=
  (contDiff_const (c := base p)).add (turn.contDiff.const_smul (p 2))

theorem field_skew (x v w : Point 3) :
    ⟪v,fderiv ℝ (field p) x w⟫ + ⟪w,fderiv ℝ (field p) x v⟫ = 0 := by
  rw [(field_deriv p x).fderiv]
  change ⟪v,p 2 • (w 0 • axis 1 - w 1 • axis 0)⟫ +
    ⟪w,p 2 • (v 0 • axis 1 - v 1 • axis 0)⟫ = 0
  simp only [real_inner_smul_right,inner_sub_right,NavierStokes.Potential.inner_axis]
  ring

theorem field_surfaceDiv {x : Point 3} (hx : x ∈ frontier D.carrier) :
    D.surfaceDiv (field p) x = 0 := by
  let A := fderiv ℝ (field p) x
  have hz (v : Point 3) : ⟪A v,v⟫ = 0 := by
    rw [real_inner_comm]
    exact (add_self_eq_zero.mp (field_skew p x v v))
  have hd (i : Fin 3) : A (axis i) i = 0 := by
    rw [← NavierStokes.Potential.inner_axis,hz]
  have hn := hz (D.normal x)
  conv_lhs at hn => arg 3; rw [← sum_axis (D.normal x)]
  simp only [inner_sum,real_inner_smul_right,NavierStokes.Potential.inner_axis] at hn
  change ∑ i, A (D.wallAxis i x) i = 0
  simp only [wallAxis,D.normalExtension_eq hx,map_sub,map_smul,PiLp.sub_apply,
    PiLp.smul_apply,smul_eq_mul,hd,zero_sub,Finset.sum_neg_distrib,hn,neg_zero]

def act (f : Point 3 → ℝ) (x : Point 3) := fderiv ℝ f x (field p x)

theorem act_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (act p f) :=
  (hf.fderiv_right (by simp)).clm_apply (field_regular p)

theorem act_support (f : Point 3 → ℝ) : tsupport (act p f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  rw [act,fderiv_of_notMem_tsupport ℝ hn]
  rfl

variable {p} (hp : p ∈ tangentMotions D field)

include hp in
theorem act_integral (hf : ContDiff ℝ ∞ f) : (∫ x, act p f x ∂D.surface) = 0 := by
  have h := surface_green hf (field_regular p) (D := D) (fun x hx => hp ⟨x,hx⟩)
  have he : (∫ x, f x * D.surfaceDiv (field p) x ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    simp [field_surfaceDiv p hx]
  rw [he,eq_comm,neg_eq_zero] at h
  exact h

theorem wallIntegral {u : Point 3 → ℝ} (hu : Continuous u) : Integrable u D.surface :=
  integrable_on_support D.compact_boundary D.ae_boundary hu.continuousOn

include hp in
theorem act_skew (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ x, f x * act p g x ∂D.surface) = -(∫ x, g x * act p f x ∂D.surface) := by
  have h := act_integral hp (hf.mul hg)
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add (wallIntegral (hf.mul (act_smooth p hg)).continuous)
    (wallIntegral (hg.mul (act_smooth p hf)).continuous),← h]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only [act]
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

end NavierStokes.Stress.External.Rigid
