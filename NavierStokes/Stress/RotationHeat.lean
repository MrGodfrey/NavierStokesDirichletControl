module

public import NavierStokes.Stress.RotationTransport
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Layers Osc

variable {p : Point 3} {T : D.TubeWidth} {a b t δ C κ ε : ℝ}
    {B : Data D (Ioo a b) Q} {U : Field 3}

theorem regular_scale {A : Field 3} (h : Regular A) (r : ℝ) : Regular (r • A) :=
  (contDiff_const (c := r)).smul (show ContDiff ℝ ∞ (Function.uncurry A) from h)

theorem grad_scale {g : Point 3 → ℝ} (h : ContDiff ℝ ∞ g) (r : ℝ) (x : Point 3) :
    gradient (r • g) x = r • gradient g x := by
  rw [gradient,gradient,fderiv_const_smul (h.differentiable (by simp) x),map_smul]

theorem div_scale {A : Field 3} (h : Regular A) (r t : ℝ) (x : Point 3) :
    Piola.div ((r • A) t) x = r • Piola.div (A t) x := by
  rw [Piola.div,Piola.div,Pi.smul_apply,fderiv_const_smul
    ((h.slice t).differentiable (by simp) _),map_smul]

theorem heat_scale {A : Field 3} (h : Regular A) (r t : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    Osc.heat D (r • A) t x = r • Osc.heat D A t x := by
  have hh := ((regular_time h x).differentiable (by simp) t).hasDerivAt.const_smul r
  have hs := h.slice t
  have hl : D.vectorLaplace (r • A t) x = r • D.vectorLaplace (A t) x := by
    rw [D.vectorLaplace_eq _ hx,D.vectorLaplace_eq _ hx,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hd := ((hs.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := axis i))).differentiable (by simp) x
    simp only [fun y => fderiv_const_smul (hs.differentiable (by simp) y) r,smul_apply]
    exact DFunLike.congr_fun (hd.hasFDerivAt.const_smul r).fderiv _
  rw [Osc.heat,Osc.heat,Pi.smul_apply,hl,show deriv (fun s => (r • A) s x) t = _ from hh.deriv,
    smul_sub]

theorem mixed_scale {A : Field 3} (h : Regular A) (U : Field 3) (r t : ℝ) (x : Point 3) :
    Osc.mixed U (r • A) t x = r • Osc.mixed U A t x := by
  simp only [Osc.mixed,Pi.smul_apply,map_smul,
    fderiv_const_smul ((h.slice t).differentiable (by simp) x) r,smul_apply,smul_add]

theorem mixed_add {A V : Field 3} (h : Regular A) (k : Regular V) (U : Field 3)
    (t : ℝ) (x : Point 3) :
    Osc.mixed U (A + V) t x = Osc.mixed U A t x + Osc.mixed U V t x := by
  simp only [Osc.mixed,Pi.add_apply,map_add,
    fderiv_add ((h.slice t).differentiable (by simp) x)
      ((k.slice t).differentiable (by simp) x),add_apply]
  abel

theorem transport_scale {A : Field 3} (h : Regular A) (r t : ℝ) (x : Point 3) :
    Osc.transport (r • A) t x = r^2 • Osc.transport A t x := by
  simp only [Osc.transport,Pi.smul_apply,map_smul,
    fderiv_const_smul ((h.slice t).differentiable (by simp) x) r,smul_apply,sq,mul_smul]

variable {J : Type} [Fintype J] {c : FourierSum 3 J} (S : B.Layer T a b c δ C κ)

def heatPotential : Scalar 3 :=
  fun t => atTime (spinSignalPressure B δ) t +
    atTime (Osc.dt 3 ⟨Function.uncurry S.P,S.potential⟩) t

theorem heatPotential_smooth : ContDiff ℝ ∞ (Function.uncurry (heatPotential S)) :=
  (regular (spinSignalPressure B δ)).add
    (regular (Osc.dt 3 ⟨Function.uncurry S.P,S.potential⟩))

theorem Z_heat (ht : t ∈ Ioo a b) {x : Point 3} (hx : x ∈ D.carrier) :
    Osc.heat D (Z S) t x = gradient (heatPotential S t) x + atTime (spinInjected B δ) t x • axis 2 := by
  let R := Osc.dt 3 ⟨Function.uncurry S.P,S.potential⟩
  have hp : D.ScalarFamily S.P := S.potential.contDiffOn
  have he : (fun y => deriv (fun s => S.P s y) t) = atTime R t := by
    funext y
    exact (atTime_dt ⟨Function.uncurry S.P,S.potential⟩ t y).deriv
  have hh := hp.gradient_time t hx
  rw [he] at hh
  have hr : Osc.heat D S.R t x = gradient (atTime R t) x := by
    rw [Osc.heat,S.laplace t (Ioo_subset_Icc_self ht) _ hx,sub_zero]
    exact (hh.congr_of_eventuallyEq
      (show (fun s => S.R s x) =ᶠ[𝓝 t] (fun s => gradient (S.P s) x) from
        (isOpen_Ioo.eventually_mem ht).mono fun s hs => (S.grad s (Ioo_subset_Icc_self hs) x hx).symm)).deriv
  rw [Z,heat_add_field (spinSignal_regular B δ) S.repair t hx,spinSignal_heat B δ t hx,hr,
    heatPotential,grad_add (atTime_smooth _ _) (atTime_smooth _ _),add_right_comm]

end
end NavierStokes.Stress.Rotation
