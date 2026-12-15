module

public import NavierStokes.Stress.SpinMotion
import Mathlib.Tactic.Linarith

/-!
# Infinitesimal rotation of ambient scalar functions

The skew part of the rigid derivative cancels in a gradient pairing.
Applying the identity to a defining function proves preservation of the
homogeneous Neumann boundary condition.
-/

@[expose] public section

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Stress.External.Rigid

open Domain NavierStokes.Potential

variable {D : Domain 3} (p : Point 3) {f g : Point 3 → ℝ}

theorem grad_regular (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) :=
  (toDual ℝ (Point 3)).symm.contDiff.comp (hf.fderiv_right (by simp))

theorem act_gradient_pair (hf : ContDiff ℝ ∞ f) (x w : Point 3) :
    fderiv ℝ (act p f) x w = ⟪gradient f x,fderiv ℝ (field p) x w⟫ +
      ⟪fderiv ℝ (gradient f) x (field p x),w⟫ := by
  have he : act p f = fun y => ⟪gradient f y,field p y⟫ := by
    funext y
    rw [inner_gradient_left];rfl
  rw [he,fderiv_inner_apply ℝ ((grad_regular hf).differentiable (by simp) x)
    ((field_deriv p x).differentiableAt),
    symmetric_gradient hf.contDiffAt EventuallyEq.rfl w (field p x),real_inner_comm w]

theorem act_gradient (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Point 3) :
    act p (fun y => ⟪gradient f y,gradient g y⟫) x =
      fderiv ℝ (act p f) x (gradient g x) + fderiv ℝ (act p g) x (gradient f x) := by
  rw [act,fderiv_inner_apply ℝ ((grad_regular hf).differentiable (by simp) x)
    ((grad_regular hg).differentiable (by simp) x),act_gradient_pair p hf,act_gradient_pair p hg,
    real_inner_comm (gradient f x) (fderiv ℝ (gradient g) x (field p x))]
  linarith only [field_skew p x (gradient f x) (gradient g x)]

def Neumann (D : Domain 3) (f : Point 3 → ℝ) :=
  ∀ x ∈ frontier D.carrier, fderiv ℝ f x (D.normal x) = 0

theorem Neumann.tangent (hn : Neumann D f) (x) (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,gradient f x⟫ = 0 := by
  rw [real_inner_comm,inner_gradient_left,hn x hx]

variable {p} (hp : p ∈ tangentMotions D field)

include hp

theorem act_neumann (hf : ContDiff ℝ ∞ f) (hn : Neumann D f) : Neumann D (act p f) := by
  obtain ⟨r,hr,_,he⟩ := D.radius_exists
  have hg (x) (hx : x ∈ frontier D.carrier) : gradient r x = D.normal x := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left,(he x hx).2]
  intro x hx
  have h₁ : act p (fun y => ⟪gradient f y,gradient r y⟫) x = 0 := by
    apply tangent_deriv_zero hx (show ⟪D.normal x,field p x⟫ = 0 from hp ⟨x,hx⟩)
      (((grad_regular hf).inner ℝ (grad_regular hr)).differentiable (by simp) x)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hg y hy,inner_gradient_left,hn y hy]
  have h₂ : fderiv ℝ (act p r) x (gradient f x) = 0 := by
    apply tangent_deriv_zero hx (hn.tangent x hx) ((act_smooth p hr).differentiable (by simp) x)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [act,(he y hy).2]
    exact hp ⟨y,hy⟩
  rwa [act_gradient p hf hr,h₂,add_zero,hg x hx] at h₁

theorem mixed_skew (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hn : Neumann D f) (hm : Neumann D g) :
    (∫ x, act p f x * D.surfaceDiv (gradient g) x ∂D.surface) =
      -(∫ x, act p g x * D.surfaceDiv (gradient f) x ∂D.surface) := by
  rw [surface_green (act_smooth p hf) (grad_regular hg) hm.tangent,
    surface_green (act_smooth p hg) (grad_regular hf) hn.tangent]
  have h := act_integral hp ((grad_regular hf).inner ℝ (grad_regular hg))
  simp_rw [act_gradient p hf hg] at h
  rw [integral_add
    (wallIntegral (((act_smooth p hf).continuous_fderiv (by simp)).clm_apply
      (grad_regular hg).continuous))
    (wallIntegral (((act_smooth p hg).continuous_fderiv (by simp)).clm_apply
      (grad_regular hf).continuous))] at h
  linarith only [h]

theorem mixed_zero (hf : ContDiff ℝ ∞ f) (hn : Neumann D f) :
    (∫ x, act p f x * D.surfaceDiv (gradient f) x ∂D.surface) = 0 := by
  linarith only [mixed_skew hp hf hf hn hn]

end NavierStokes.Stress.External.Rigid
