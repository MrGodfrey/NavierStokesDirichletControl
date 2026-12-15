module

public import NavierStokes.Stress.SpinDerivative
import Mathlib.Tactic.Ring

/-! # Rigid differentiation commutes with the Laplacian and vertical derivative -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Stress.External.Rigid

open Domain NavierStokes.Potential

variable (p : Point 3) {f g : Point 3 → ℝ}

theorem dir_comm (hf : ContDiff ℝ ∞ f) (v w : Point 3) :
    dir v (dir w f) = dir w (dir v f) := by
  funext x
  have h := hf.contDiffAt (x := x)
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

theorem dir_act (hf : ContDiff ℝ ∞ f) (v : Point 3) :
    dir v (act p f) = act p (dir v f) + dir ((p 2 • turn) v) f := by
  funext x
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold dir act
  rw [fderiv_clm_apply hd (field_deriv p x).differentiableAt,Pi.add_apply,
    fderiv_clm_apply hd (differentiableAt_const _),(field_deriv p x).fderiv]
  simp [(hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v (field p x),add_comm]

theorem vertical_act (hf : ContDiff ℝ ∞ f) :
    dir (axis 2) (act p f) = act p (dir (axis 2) f) := by
  have h : (p 2 • turn) (axis 2) = 0 := by rw [← (field_deriv p 0).fderiv,height_independent]
  rw [dir_act p hf,h,show dir 0 f = 0 by funext x;simp [dir],add_zero]

theorem second_act (hf : ContDiff ℝ ∞ f) (v x : Point 3) :
    dir v (dir v (act p f)) x = act p (dir v (dir v f)) x +
      2 * dir v (dir ((p 2 • turn) v) f) x := by
  rw [dir_act p hf]
  have he (a b : Point 3 → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
      dir v (a+b) x = dir v a x + dir v b x := by
    rw [dir,fderiv_add (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)]
    rfl
  rw [he _ _ (act_smooth p (dir_smooth _ hf)) (dir_smooth _ hf),
    dir_act p (dir_smooth v hf),Pi.add_apply,dir_comm hf ((p 2 • turn) v) v]
  ring

theorem act_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    act p (f+g) = act p f + act p g := by
  funext x
  rw [act,fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem lap_act (hf : ContDiff ℝ ∞ f) :
    NavierStokes.Potential.lap (act p f) = act p (NavierStokes.Potential.lap f) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (dir (axis i) (dir (axis i) f)) :=
    dir_smooth _ (dir_smooth _ hf)
  have he : NavierStokes.Potential.lap f = dir (axis 0) (dir (axis 0) f) +
      dir (axis 1) (dir (axis 1) f) + dir (axis 2) (dir (axis 2) f) := by
    funext x
    rw [NavierStokes.Potential.lap,Fin.sum_univ_three]
    rfl
  have h₀ : dir ((p 2 • turn) (axis 0)) f = p 2 • dir (axis 1) f := by
    funext y
    simp [dir,turn,axis,EuclideanSpace.single,EuclideanSpace.proj]
  have h₁ : dir ((p 2 • turn) (axis 1)) f = -(p 2) • dir (axis 0) f := by
    funext y
    simp [dir,turn,axis,EuclideanSpace.single,EuclideanSpace.proj]
  have h₂ : dir ((p 2 • turn) (axis 2)) f = 0 := by
    funext y
    simp [dir,turn,axis,EuclideanSpace.single,EuclideanSpace.proj]
  have hs (a : ℝ) (i j : Fin 3) (x : Point 3) :
      dir (axis i) (a • dir (axis j) f) x = a * dir (axis i) (dir (axis j) f) x := by
    rw [dir,fderiv_const_smul ((dir_smooth _ hf).differentiable (by simp) x)]
    rfl
  funext x
  rw [he,act_add (f := dir (axis 0) (dir (axis 0) f) + dir (axis 1) (dir (axis 1) f)) p ((h 0).add (h 1) : ContDiff ℝ ∞ (dir (axis 0) (dir (axis 0) f) + dir (axis 1) (dir (axis 1) f))) (h 2),act_add p (h 0) (h 1),
    NavierStokes.Potential.lap,Fin.sum_univ_three]
  simp only [second_act p hf,h₀,h₁,h₂,hs,Pi.add_apply,dir_comm hf (axis 1) (axis 0)]
  rw [show dir (axis 2) 0 x = 0 by simp [dir]]
  ring

def spinInput {D : Domain 3} (H : 𝓓(D.region, ℝ)) : 𝓓(D.region, ℝ) :=
  ⟨act p H,act_smooth p H.contDiff,
    H.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (act_support p _),
    (act_support p _).trans H.tsupport_subset⟩

theorem spinInput_support {D : Domain 3} (H : 𝓓(D.region, ℝ)) :
    tsupport (spinInput p H) ⊆ tsupport H := act_support p _

end NavierStokes.Stress.External.Rigid
