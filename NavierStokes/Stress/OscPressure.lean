module

public import NavierStokes.Stress.OscFast
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers

abbrev Scalar (d : ℕ) := ℝ → Point d → ℝ

theorem scalar_slice {p : Scalar d} (hp : ContDiff ℝ ∞ (Function.uncurry p)) (t : ℝ) :
    ContDiff ℝ ∞ (p t) := hp.comp (f := fun y => (t,y)) (contDiff_const.prodMk contDiff_id)

theorem grad_add {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Point d) : gradient (f+g) x = gradient f x + gradient g x := by
  simp only [gradient,fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    map_add]

theorem grad_sub {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Point d) : gradient (f-g) x = gradient f x - gradient g x := by
  simp only [gradient,fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    map_sub]

theorem kinetic_smooth {A : Point d → Point d} (ha : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (kinetic A) :=
  contDiff_const.mul (ha.inner ℝ ha)

theorem kinetic_cross {A : Point d → Point d} (ha : ContDiff ℝ ∞ A) (x : Point d) :
    Domain.crossForce A A x = fderiv ℝ A x (A x) - gradient (kinetic A) x := by
  have h : kinetic A = (2:ℝ)⁻¹ • (fun x => ⟪A x,A x⟫) := rfl
  rw [Domain.crossForce,h,gradient,gradient,
    fderiv_const_smul ((ha.inner ℝ ha).differentiable (by simp) x),map_smul]
  module

variable {ι : Type} [Fintype ι] {a b : ℝ} {W : ι → Wave D (Ioo a b) Q j} {U : Field d}
    (n : ι → ℕ) (P : Projections W U) (δ : ℝ) (p : Scalar d) (pc : Smooth (SpaceTime d))

def phasePressure : Scalar d := fun t => oscPressure n P t (angle δ t)

def basePressure : Scalar d := fun t =>
  p t + atTime pc t + phasePressure n P δ t - atTime (signalPressure n W δ) t -
    kinetic (signal n W δ t)

theorem basePressure_smooth (hp : ContDiff ℝ ∞ (Function.uncurry p)) :
    ContDiff ℝ ∞ (Function.uncurry (basePressure n P δ p pc)) := by
  have ha : ContDiff ℝ ∞ (Function.uncurry (signal n W δ)) := signal_regular n W δ
  exact (((hp.add (regular pc)).add (pressure_smooth n P _ (angle_smooth δ))).sub
    (regular (signalPressure n W δ))).sub (contDiff_const.mul (ha.inner ℝ ha))

theorem basePressure_gradient (hp : ContDiff ℝ ∞ (Function.uncurry p)) (t : ℝ) (x : Point d) :
    gradient (basePressure n P δ p pc t) x =
      gradient (p t) x + gradient (atTime pc t) x + gradient (oscPressure n P t (angle δ t)) x -
        gradient (atTime (signalPressure n W δ) t) x - gradient (kinetic (signal n W δ t)) x := by
  have hp' := scalar_slice hp t
  have hc := atTime_smooth pc t
  have ho : ContDiff ℝ ∞ (phasePressure n P δ t) :=
    scalar_slice (p := phasePressure n P δ) (pressure_smooth n P _ (angle_smooth δ)) t
  have hs := atTime_smooth (signalPressure n W δ) t
  have hk := kinetic_smooth ((signal_regular n W δ).slice t)
  unfold basePressure
  erw [grad_sub (((hp'.add hc).add ho).sub hs) hk,grad_sub ((hp'.add hc).add ho) hs,
    grad_add (hp'.add hc) ho,grad_add hp' hc]

  rfl

theorem regular_add {A B : Field d} (ha : Regular A) (hb : Regular B) :
    Regular (A+B) := (show ContDiff ℝ ∞ (Function.uncurry A) from ha).add hb

def transport (A : Field d) (t : ℝ) (x : Point d) :=
  fderiv ℝ (A t) x (A t x)

theorem pointNS_eq (D : Domain d) (U : Field d) (p : Scalar d) (t : ℝ) (x : Point d) :
    D.pointNS U p t x = heat D U t x + transport U t x + gradient (p t) x := rfl

theorem transport_add {A B : Field d} (ha : Regular A) (hb : Regular B)
    (t : ℝ) (x : Point d) :
    transport (A+B) t x = transport A t x + mixed A B t x + transport B t x := by
  simp only [transport,mixed,Pi.add_apply,fderiv_add ((ha.slice t).differentiable (by simp) x)
    ((hb.slice t).differentiable (by simp) x),add_apply,map_add]
  abel

theorem base_balance (hn : ∀ i, 0 < n i) (hi : Function.Injective n) (hu : Regular U)
    (hp : ContDiff ℝ ∞ (Function.uncurry p)) (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    D.pointNS (U+signal n W δ) (basePressure n P δ p pc) t x +
      oscillation (corrector n P) t (angle δ t) x =
      D.pointNS U p t x + (∑ i, Domain.meanForce ((W i).A t) x) +
        gradient (atTime pc t) x + atTime (injected n W δ) t x • axis j := by
  have ha := signal_regular n W δ
  have he : oscillation (corrector n P) t (angle δ t) x +
      gradient (oscPressure n P t (angle δ t)) x =
      (∑ i, Domain.meanForce ((W i).A t) x) - (mixed U (signal n W δ) t x +
        Domain.crossForce (signal n W δ t) (signal n W δ t) x) :=
    averaged n P hn hi t (angle δ t) x
  rw [kinetic_cross (ha.slice t)] at he
  rw [pointNS_eq,pointNS_eq,heat_add_field hu ha t hx,transport_add hu ha,
    signal_heat n W δ t hx,basePressure_gradient n P δ p pc hp,
    eq_sub_of_add_eq he]
  unfold transport
  abel

end
end NavierStokes.Stress.Osc
