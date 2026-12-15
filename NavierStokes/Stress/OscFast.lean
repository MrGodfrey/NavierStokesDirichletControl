module

public import NavierStokes.Stress.OscSignal
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers

variable {J : Type} [Fintype J]

theorem synthesis_laplace (c : J → ℝ) {A : J → Point d → Point d}
    (ha : ∀ i, ContDiff ℝ ∞ (A i)) {x : Point d} (hx : x ∈ D.carrier) :
    D.vectorLaplace (synthesis c A) x = ∑ i, c i • D.vectorLaplace (A i) x := by
  simp only [D.vectorLaplace_eq _ hx,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have he : (fun y => fderiv ℝ (synthesis c A) y (axis k)) =
      synthesis c (fun i y => fderiv ℝ (A i) y (axis k)) :=
    funext fun y => synthesis_deriv c ha y _
  rw [he,synthesis_deriv]
  exact fun i => ((ha i).fderiv_right (by simp)).clm_apply contDiff_const

variable (c : FourierSum d J) (δ : ℝ)

def waveWeight (i : J) (t : ℝ) := δ^2 * c.g i (angle δ t)

def fast : Field d := fun t =>
  synthesis (fun i => waveWeight c δ i t) (fun i => c.F i t)

theorem fast_eq (t : ℝ) (x : Point d) :
    fast c δ t x = δ^2 • c.eval t (angle δ t) x := by
  simp only [fast,synthesis,waveWeight,FourierSum.eval,Finset.smul_sum,mul_smul]

theorem fast_smooth : Regular (fast c δ) := by
  change ContDiff ℝ ∞ (fun z : SpaceTime d =>
    ∑ i, waveWeight c δ i z.1 • c.F i z.1 z.2)
  exact ContDiff.sum fun i _ =>
    ((contDiff_const (c := δ^2)).mul
      ((c.trig i).smooth.comp ((angle_smooth δ).comp contDiff_fst))).smul (c.smooth i)

omit [Fintype J] in
theorem waveWeight_deriv (hδ : 0 < δ) (i : J) (t : ℝ) :
    HasDerivAt (waveWeight c δ i) (deriv (c.g i) (angle δ t)) t := by
  have h : HasDerivAt (angle δ) (1 / δ^2) t := (hasDerivAt_id' t).div_const _
  have hh := (((c.trig i).smooth.differentiable (by simp) (angle δ t)).hasDerivAt.comp t h).const_mul (δ^2)
  rw [show δ^2 * (deriv (c.g i) (angle δ t) * (1 / δ^2)) =
    deriv (c.g i) (angle δ t) by field_simp] at hh
  exact hh

def slowHeat (D : Domain d) (c : FourierSum d J) (t θ : ℝ) (x : Point d) :=
  ∑ i, c.g i θ • heat D (c.F i) t x

theorem fast_heat (hδ : 0 < δ) (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    heat D (fast c δ) t x =
      oscillation c t (angle δ t) x + δ^2 • slowHeat D c t (angle δ t) x := by
  have ht (i : J) := (waveWeight_deriv c δ hδ i t).smul
    (((regular_time (c.smooth i) x).differentiable (by simp) t).hasDerivAt)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ht i)
  rw [heat,show deriv (fun s => fast c δ s x) t = _ from hh.deriv]
  rw [fast,synthesis_laplace _ (fun i => Regular.slice (c.smooth i) t) hx]
  simp only [oscillation,slowHeat,heat,waveWeight,mul_smul,Finset.smul_sum,
    smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

variable {ι : Type} [Fintype ι] {a b : ℝ} {W : ι → Wave D (Ioo a b) Q j} {U : Field d}
    (n : ι → ℕ) (P : Projections W U)

theorem fast_div (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    Piola.div (fast (corrector n P) δ t) x = 0 :=
  synthesis_div _ (A := fun i => (P i).V t) (fun i => (P i).smooth.slice t)
    (fun i => solenoidal_div ((P i).div t) hx)

theorem fast_tangent (t : ℝ) {x : Point d} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,fast (corrector n P) δ t x⟫ = 0 := by
  simp only [fast,synthesis,corrector,inner_sum,real_inner_smul_right,
    fun i => (P i).tangent t x hx,mul_zero,Finset.sum_const_zero]

end
end NavierStokes.Stress.Osc
