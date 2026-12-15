module

public import NavierStokes.Potential.MotionHarmonic
import Mathlib.Tactic.Abel

/-! # Cancellation of both singular transport coefficients -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain.ReturnMotion

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)}
  {w₀ w : Point d → Point d} (M : D.ReturnMotion B C K)
  {φ : ℝ → Point d → ℝ} {x : Point d}

def bernoulli (φ : ℝ → Point d → ℝ) (t : ℝ) (x : Point d) :=
  deriv (fun s => φ s x) t + kinetic (M.U t) x

theorem bernoulli_smooth (hφ : D.TimePotential B M.U φ) : D.ScalarFamily (M.bernoulli φ) := by
  have hu := M.generated.smooth
  exact (D.timeDeriv_joint hφ.smooth).add (contDiffOn_const.mul (hu.inner ℝ hu))

theorem velocity_time (hφ : D.TimePotential B M.U φ) (t : ℝ) (hx : x ∈ D.carrier)
    (hn : x ∉ B) :
    deriv (fun s => M.U s x) t = gradient (fun y => deriv (fun s => φ s y) t) x := by
  have he : (fun s => M.U s x) = (fun s => gradient (φ s) x) := by
    funext s
    rw [hφ.gradient s ⟨subset_closure hx,hn⟩,gradientWithin,gradient,
      fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)]
  rw [he]
  exact (ScalarFamily.gradient_time hφ.smooth t hx).deriv

theorem bernoulli_gradient (hφ : D.TimePotential B M.U φ) (t : ℝ)
    (hx : x ∈ D.carrier) (hn : x ∉ closure B) :
    gradient (M.bernoulli φ t) x =
      deriv (fun s => M.U s x) t + fderiv ℝ (M.U t) x (M.U t x) := by
  have h₁ := closure_diff_at ((ScalarFamily.time_smooth hφ.smooth).spatial t) hx
  have h₂ := closure_diff_at (M.generated.spatial t).smooth hx
  have hk : DifferentiableAt ℝ (kinetic (M.U t)) x :=
    (h₂.inner ℝ h₂).const_mul _
  rw [M.velocity_time hφ t hx (fun h => hn (subset_closure h))]
  have he := kinetic_gradient h₂
  rw [(M.generated.spatial t).adjoint hx hn] at he
  rw [← he]
  unfold bernoulli
  rw [gradient,fderiv_fun_add h₁ hk,map_add]
  rfl

namespace Material

variable [NeZero d] {M} (P : M.Material w₀ w)

def advected (t : ℝ) (x : Point d) :=
  deriv (fun s => P.q s x) t + ⟪M.U t x,gradientWithin (P.q t) (closure D.carrier) x⟫

theorem advected_smooth : D.ScalarFamily P.advected :=
  (D.timeDeriv_joint P.q_smooth.smooth).add
    (M.generated.smooth.inner ℝ P.q_smooth.gradient_smooth)

theorem advected_gradient (t : ℝ) (hx : x ∈ D.carrier) :
    gradient (P.advected t) x =
      gradient (fun y => deriv (fun s => P.q s y) t) x +
        (fderiv ℝ (gradient (P.q t)) x (M.U t x) +
          ContinuousLinearMap.adjoint (fderiv ℝ (M.U t) x) (gradient (P.q t) x)) := by
  have he : P.advected t =ᶠ[𝓝 x] fun y =>
      deriv (fun s => P.q s y) t + ⟪M.U t y,gradient (P.q t) y⟫ := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [advected,gradientWithin,gradient,
      fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hy) subset_closure)]
  have ha := closure_diff_at (M.generated.spatial t).smooth hx
  have hq := (P.q_smooth.spatial t).contDiffAt
    (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)
  have ht := closure_diff_at (P.q_smooth.time_smooth.spatial t) hx
  rw [he.gradient_eq,← gradient_transport hq ha,gradient,
    fderiv_fun_add ht (ha.inner ℝ (gradient_differentiable hq)),map_add]
  rfl

theorem v_time (t : ℝ) (hx : x ∈ D.carrier) :
    deriv (fun s => P.v s x) t =
      deriv (fun s => P.field s x) t - gradient (fun y => deriv (fun s => P.q s y) t) x := by
  have hd := time_partial ((smooth_at P.field_smooth t hx).differentiableAt (by simp))
  rw [hd.deriv]
  exact ((hd.sub (P.q_smooth.gradient_time t hx)).congr_of_eventuallyEq
    (Eventually.of_forall (fun s => P.v_interior s hx))).deriv

theorem v_space (t : ℝ) (hx : x ∈ D.carrier) :
    fderiv ℝ (P.v t) x = fderiv ℝ (P.field t) x - fderiv ℝ (gradient (P.q t)) x := by
  have he : P.v t =ᶠ[𝓝 x] P.field t - gradient (P.q t) :=
    (eventually_mem_set.mpr (D.isOpen.mem_nhds hx)).mono fun _ hy => P.v_interior t hy
  rw [he.fderiv_eq,fderiv_sub (closure_diff_at (P.field_fixed t) hx)
    (gradient_differentiable ((P.q_smooth.spatial t).contDiffAt
      (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)))]

theorem v_lie (t : ℝ) (hx : x ∈ D.carrier) :
    deriv (fun s => P.v s x) t + fderiv ℝ (P.v t) x (M.U t x) +
      ContinuousLinearMap.adjoint (fderiv ℝ (M.U t) x) (P.v t x) +
        gradient (P.advected t) x = P.source t x := by
  rw [← P.lie t hx,P.v_time t hx,P.v_space t hx,P.v_interior t hx,
    sub_apply,map_sub,P.advected_gradient t hx]
  abel

theorem transport_cancel (t : ℝ) (hx : x ∈ D.carrier) (hn : x ∉ closure B)
    (hc : x ∉ C) :
    deriv (fun s => P.v s x) t - D.vectorLaplace (M.U t) x +
      fderiv ℝ (P.v t) x (M.U t x) + fderiv ℝ (M.U t) x (P.v t x) +
        gradient (P.advected t) x = 0 := by
  have hz : P.source t x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry P.source) (x := (t,x))
      (fun h => hc (P.source_inside h).2)
  have he := P.v_lie t hx
  rw [(M.generated.spatial t).adjoint hx hn,hz] at he
  rw [(M.generated.spatial t).laplace hx hn,sub_zero]
  exact he

end Material

end NavierStokes.Domain.ReturnMotion
