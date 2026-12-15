module

public import NavierStokes.Control.VectorClassical
public import NavierStokes.Potential.MotionScale
public import NavierStokes.BoundaryLocal.Ramp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # Exact equation for a temporal interpolation of two smooth flows -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain

variable {d : ℕ} {D : Domain d} {a b t : ℝ} {x : Point d}

structure Pair (d : ℕ) where
  U : ℝ → Point d → Point d
  p : ℝ → Point d → ℝ
  smooth : ContDiff ℝ ∞ U.uncurry
  pressure : ContDiff ℝ ∞ p.uncurry

namespace Pair

variable (P Q : Pair d) {χ : ℝ → ℝ}

def bg : Background d := ⟨P.U.uncurry,P.smooth⟩

theorem slice (t : ℝ) : ContDiff ℝ ∞ (P.U t) := P.bg.slice_smooth t

theorem scalar (t : ℝ) : ContDiff ℝ ∞ (P.p t) :=
  P.pressure.comp (contDiff_const.prodMk contDiff_id)

theorem time (x : Point d) : ContDiff ℝ ∞ (fun t => P.U t x) :=
  P.smooth.comp (contDiff_id.prodMk contDiff_const)

def blend (hχ : ContDiff ℝ ∞ χ) : Pair d where
  U t := χ t • (Q.U t - P.U t) + P.U t
  p t := χ t • (Q.p t - P.p t) + P.p t
  smooth := ((hχ.comp contDiff_fst).smul (Q.smooth.sub P.smooth)).add P.smooth
  pressure := ((hχ.comp contDiff_fst).smul (Q.pressure.sub P.pressure)).add P.pressure

def SameNear (t : ℝ) : Prop := ∀ᶠ s in 𝓝 t, P.U s = Q.U s ∧ P.p s = Q.p s

def ExactAt (D : Domain d) (t : ℝ) : Prop :=
  ∀ x ∈ D.carrier, Piola.div (P.U t) x = 0 ∧ D.pointNS P.U P.p t x = 0

def Models (D : Domain d) (u : D.Path) (t : ℝ) : Prop :=
  P.ExactAt D t ∧ ⇑(u t) =ᵐ[D.bulk] P.U t

variable {P Q}

theorem SameNear.velocity (h : P.SameNear Q t) : P.U t = Q.U t :=
  h.self_of_nhds.1

theorem SameNear.ns (h : P.SameNear Q t) (D : Domain d) (x : Point d) :
    D.pointNS P.U P.p t x = D.pointNS Q.U Q.p t x := by
  have he : (fun s => P.U s x) =ᶠ[𝓝 t] fun s => Q.U s x :=
    h.mono fun _ hs => congrFun hs.1 x
  rw [pointNS,pointNS,h.velocity,h.self_of_nhds.2,he.deriv_eq]

theorem SameNear.exactAt (h : P.SameNear Q t) (hq : Q.ExactAt D t) : P.ExactAt D t := by
  intro x hx
  rw [h.ns,h.velocity]
  exact hq x hx

theorem SameNear.models {u : D.Path} (h : P.SameNear Q t) (hq : Q.Models D u t) :
    P.Models D u t := ⟨h.exactAt hq.1,by rw [h.velocity]; exact hq.2⟩

variable (P Q) (hχ : ContDiff ℝ ∞ χ)

theorem blend_zero (h : χ t = 0) :
    (P.blend Q hχ).U t = P.U t ∧ (P.blend Q hχ).p t = P.p t := by simp [blend,h]

theorem blend_one (h : χ t = 1) :
    (P.blend Q hχ).U t = Q.U t ∧ (P.blend Q hχ).p t = Q.p t := by simp [blend,h]

theorem blend_div (hP : Piola.div (P.U t) x = 0) (hQ : Piola.div (Q.U t) x = 0) :
    Piola.div ((P.blend Q hχ).U t) x = 0 := by
  have hp := (P.slice t).differentiable (by simp) x
  have hq := (Q.slice t).differentiable (by simp) x
  unfold Piola.div at *
  change Piola.tr (fderiv ℝ (χ t • (Q.U t - P.U t) + P.U t) x) = _
  rw [fderiv_add ((hq.sub hp).const_smul _) hp,fderiv_const_smul (hq.sub hp),
    fderiv_sub hq hp,map_add,map_smul,map_sub,hP,hQ,sub_zero,smul_zero,add_zero]

private theorem blend_time (t : ℝ) (x : Point d) :
    deriv (fun s => (P.blend Q hχ).U s x) t =
      deriv χ t • (Q.U t x - P.U t x) +
      χ t • (deriv (fun s => Q.U s x) t - deriv (fun s => P.U s x) t) +
      deriv (fun s => P.U s x) t := by
  have hp := ((P.time x).differentiable (by simp) t).hasDerivAt
  have hq := ((Q.time x).differentiable (by simp) t).hasDerivAt
  have hh := ((hχ.differentiable (by simp) t).hasDerivAt.smul (hq.sub hp)).add hp
  rw [add_comm (deriv χ t • _)]
  exact hh.deriv

private theorem blend_laplace (hx : x ∈ D.carrier) (t : ℝ) :
    D.vectorLaplace ((P.blend Q hχ).U t) x =
      χ t • (D.vectorLaplace (Q.U t) x - D.vectorLaplace (P.U t) x) +
        D.vectorLaplace (P.U t) x := by
  have hp := (P.slice t).contDiffOn (s := closure D.carrier)
  have hq := (Q.slice t).contDiffOn (s := closure D.carrier)
  have hh := D.vectorLaplace_smul_add hp hq (subset_closure hx) (-1)
  rw [neg_one_smul,neg_one_smul,add_comm,← sub_eq_add_neg,add_comm,
    ← sub_eq_add_neg] at hh
  exact (D.vectorLaplace_smul_add (hq.sub hp) hp (subset_closure hx) (χ t)).trans
    (congrArg (fun v => χ t • v + D.vectorLaplace (P.U t) x) hh)

private theorem blend_gradient (t : ℝ) (x : Point d) :
    gradient ((P.blend Q hχ).p t) x =
      χ t • (gradient (Q.p t) x - gradient (P.p t) x) + gradient (P.p t) x := by
  have hp := (P.scalar t).differentiable (by simp) x
  have hq := (Q.scalar t).differentiable (by simp) x
  simp only [blend,gradient,fderiv_add ((hq.sub hp).const_smul (χ t)) hp,
    fderiv_const_smul (hq.sub hp),fderiv_sub hq hp,map_add,map_sub,map_smul]

set_option maxHeartbeats 500000 in
theorem blend_ns (hx : x ∈ D.carrier) (hp : D.pointNS P.U P.p t x = 0)
    (hq : D.pointNS Q.U Q.p t x = 0) :
    D.pointNS (P.blend Q hχ).U (P.blend Q hχ).p t x =
      deriv χ t • (Q.U t x - P.U t x) +
      (χ t * (χ t - 1)) • fderiv ℝ (Q.U t - P.U t) x (Q.U t x - P.U t x) := by
  have ha := (P.slice t).differentiable (by simp) x
  have hb := (Q.slice t).differentiable (by simp) x
  have hz : χ t • (D.pointNS Q.U Q.p t x - D.pointNS P.U P.p t x) + D.pointNS P.U P.p t x = 0 :=
    by rw [hp,hq,sub_zero,smul_zero,add_zero]
  conv_rhs => rw [← add_zero (_+_),← hz]
  unfold pointNS
  rw [blend_time,blend_laplace P Q hχ hx,blend_gradient]
  simp only [blend,fderiv_add ((hb.sub ha).const_smul (χ t)) ha,fderiv_const_smul (hb.sub ha),
    fderiv_sub hb ha,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,add_apply,sub_apply,smul_apply,
    map_add,map_sub,map_smul]
  module

end Pair

end NavierStokes.Linear.Boundary.Entry
