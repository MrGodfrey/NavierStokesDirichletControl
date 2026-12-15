module

public import NavierStokes.NormalWave.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A decaying plane wave on a boundary patch

The normal parameter increases into the fluid. This choice determines
the sign of both the principal tangential derivative and the decay.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Complex

variable {D : Domain d} {T : D.TubeWidth} {S : Set (Point d)} {e x : Point d} {n : ℕ}

structure Phase (T : D.TubeWidth) (e : Point d) (S : Set (Point d)) (n : ℕ) where
  slopeFn : Scalar d
  defect : Scalar d
  wall : S ⊆ frontier D.carrier
  patch_mem : S ⊆ patch T e
  amplitude : Smooth S slopeFn
  error : Smooth S defect
  trace : EqOn slopeFn (root T e) S
  identity : ∀ᶠ x in 𝓝ˢ S, pair (phase (plane e) (depth T) slopeFn)
    (phase (plane e) (depth T) slopeFn) x = depth T x ^ (n+1) * defect x

theorem patch_near (h : S ⊆ patch T e) : ∀ᶠ x in 𝓝ˢ S, x ∈ patch T e :=
  eventually_nhdsSet_iff_forall.mpr fun _ hx => (patch_open T e).eventually_mem (h hx)

theorem phase_exists (hw : S ⊆ frontier D.carrier) (h : S ⊆ patch T e) (he : ‖e‖ = 1)
    (n : ℕ) : Nonempty (Phase T e S n) := by
  have hs := patch_near h
  obtain ⟨a,v,ha,he',hv,hv'⟩ :=
    eikonal (S := S) (f := plane e) (r := depth T) (c := root T e)
      (Eventually.of_forall fun _ => (plane_smooth e).contDiffAt)
      (hs.mono fun x hx => depth_smooth T hx.1) (hs.mono fun x hx => root_smooth T e hx)
      (fun x hx => by simp [depth,T.depth_wall (hw hx)])
      (fun x hx => root_transverse T e (h hx)) (hs.mono fun x hx => root_isotropic T e he hx) n
  exact ⟨⟨a,v,hw,h,ha,hv,he',hv'⟩⟩

namespace Phase

variable (P : Phase T e S n)

def val : Scalar d := phase (plane e) (depth T) P.slopeFn

theorem smooth : Smooth S P.val :=
  phase_smooth (Eventually.of_forall fun _ => (plane_smooth e).contDiffAt)
    ((patch_near P.patch_mem).mono fun _ hx => depth_smooth T hx.1) P.amplitude

theorem transverse : ∀ᶠ x in 𝓝ˢ S, pair P.val (depth T) x ≠ 0 :=
  phase_transverse (Eventually.of_forall fun _ => (plane_smooth e).contDiffAt)
    ((patch_near P.patch_mem).mono fun _ hx => depth_smooth T hx.1) P.amplitude
    (fun _ hx => by simp [depth,T.depth_wall (P.wall hx)])
    (fun _ hx => by rw [P.trace hx]; exact root_transverse T e (P.patch_mem hx))

theorem decay : ∀ᶠ x in 𝓝ˢ S, (P.slopeFn x).re < -(1/2 : ℝ) := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  have h := (P.amplitude.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  apply (reCLM.continuous.continuousAt.comp h.continuousAt).eventually (gt_mem_nhds ?_)
  rw [Function.comp_apply,P.trace hx]
  simpa [root] using neg_lt_neg (P.patch_mem hx).2

theorem real_part (x : Point d) : (P.val x).re = T.depth x * (P.slopeFn x).re := by
  simp [val,phase,plane,depth]

theorem at_wall (hx : x ∈ S) : P.val x = I * ⟪e,x⟫ := by
  simp [val,phase,plane,depth,T.depth_wall (P.wall hx)]

theorem derivative (hx : x ∈ S) (v : Point d) :
    fderiv ℝ P.val x v = I * ⟪e,v⟫ + root T e x * ⟪T.inward x,v⟫ := by
  have h₁ := (plane_smooth e).differentiable (by simp) x
  have h₂ := (depth_smooth T (P.patch_mem hx).1).differentiableAt (by simp)
  have h₃ := (P.amplitude.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds.differentiableAt (by simp)
  unfold val phase
  rw [fderiv_fun_add h₁ (h₂.fun_mul h₃),fderiv_fun_mul h₂ h₃]
  simp [plane_deriv,depth_deriv T (P.patch_mem hx).1,P.trace hx,
    show depth T x = 0 by simp [depth,T.depth_wall (P.wall hx)]]

theorem normal (hx : x ∈ S) : fderiv ℝ P.val x (T.inward x) = -speed T e x := by
  rw [P.derivative hx,T.inward_self (P.patch_mem hx).1,root]
  simp [slope]

end Phase

end NavierStokes.NormalWave
