module

public import NavierStokes.Harmonic.Modulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact equation of the oscillating exterior input -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

open Three

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type} {T : D.TubeWidth}
    {G : Background 3} {a b s t h τ B C K κ δ m : ℝ} {M : Exterior D Q ι}
    {j : ι × Bool} {α : ι → Smooth ℝ} {X : Osc.Field 3}

open Stress.Rotation

def frequencyInput (M : Exterior D Q ι) (α : ι → Smooth ℝ) (j : ι × Bool) (δ : ℝ) :=
  scalarHeat (Three.factor ((M.n j.1 : ℝ)/δ^2) (phaseOffset j.2) * M.amplitude α j)

def frequencyPotential (M : Exterior D Q ι) (α : ι → Smooth ℝ) (j : ι × Bool) (δ : ℝ) :
    Smooth (SpaceTime 3) :=
  ⟨fun z => ((α j.1).val z.1 * tone M j δ z.1) * M.φ j z.2,
    (((α j.1).regular.comp contDiff_fst).mul
      ((Layers.Trig.basic (M.n j.1) (Exterior.unit j.2)).smooth.comp
        (contDiff_fst.div_const _))).mul ((M.rep j).regular.comp contDiff_snd)⟩

theorem primary_force (M : Exterior D Q ι) (j : ι × Bool) (G : Background 3)
    (α : ι → Smooth ℝ) (δ τ : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    linearForce G (modulate (α j.1).val (primary M j δ)) τ x =
      gradient (atTime (scalarHeat (frequencyPotential M α j δ)) τ) x +
      pulse 2 (frequencyInput M α j δ) τ x +
      (α j.1).val τ • tone M j δ τ • edge M j G τ x := by
  have hf : Regular (modulate (α j.1).val (primary M j δ)) :=
    modulate_smooth (α j.1).regular (primary_smooth M j δ)
  rw [linearForce_eq G _ τ hx,modulate_mixed (primary_smooth M j δ),
    primary,modulate_mixed (U := fun _ => M.A j) ((M.smooth j).comp contDiff_snd)]
  unfold frequencyInput Smoothing.pulse
  refine congrArg (· + (α j.1).val τ • tone M j δ τ • edge M j G τ x)
    (heat_wave hf ?_ τ hx)
  intro r y
  have he : atTime (frequencyPotential M α j δ) r =
      ((α j.1).val r * tone M j δ r) • M.φ j := rfl
  have hh : atTime (Three.factor ((M.n j.1:ℝ)/δ^2) (phaseOffset j.2) * M.amplitude α j) r y =
      tone M j δ r * ((α j.1).val r * M.H j y) := by
    rw [tone,Exterior.phase_eq]
    rfl
  rw [he,grad_scale (M.rep j).regular,hh]
  change (α j.1).val r • tone M j δ r • M.A j y = _
  rw [Exterior.A]
  module

variable (P : EdgeCancel M j G s t)

theorem fast_force (hd : 0 < δ) (τ : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    linearForce G (Osc.fast P.modes δ) τ x =
      (-tone M j δ τ) • P.V τ x +
        δ^2 • P.g (τ/δ^2) • linearForce G P.V τ x := by
  have hm : Osc.fast P.modes δ τ = δ^2 • P.g (τ/δ^2) • P.V τ := by
    funext y
    rw [fast_eq,P.eval]
    rfl
  have hb : Osc.mixed G.slice (Osc.fast P.modes δ) τ x =
      δ^2 • P.g (τ/δ^2) • Osc.mixed G.slice P.V τ x := by
    rw [← mixed_scale (show Regular P.V from P.smooth),← mixed_scale
      (regular_scale (show Regular P.V from P.smooth) _)]
    unfold Osc.mixed
    rw [hm]
    rfl
  rw [linearForce_eq G _ τ hx,fast_heat P.modes δ hd τ hx,hb,linearForce_eq G _ τ hx]
  simp only [oscillation,slowHeat,Cancels.modes,Fintype.sum_unique,angle,
    (P.primitive _).deriv,tone,smul_add,add_assoc]

variable (R : M.oneResponse T s t j P.modes δ C κ)

theorem repair_rate (ht : τ ∈ Ioo s t) {x : Point 3} (hx : x ∈ D.carrier) :
    Osc.heat D R.R τ x =
      gradient (atTime (Osc.dt 3 ⟨R.P.uncurry,R.potential⟩) τ) x := by
  have hp : D.ScalarFamily R.P := R.potential.contDiffOn
  have he : (fun y => deriv (fun σ => R.P σ y) τ) =
      atTime (Osc.dt 3 ⟨R.P.uncurry,R.potential⟩) τ := by
    funext y
    exact (atTime_dt ⟨R.P.uncurry,R.potential⟩ τ y).deriv
  have hh := hp.gradient_time τ hx
  rw [he] at hh
  rw [Osc.heat,R.laplace τ (Ioo_subset_Icc_self ht) _ hx,sub_zero]
  exact (hh.congr_of_eventuallyEq
    (show (fun σ => R.R σ x) =ᶠ[𝓝 τ] (fun σ => gradient (R.P σ) x) from
      (isOpen_Ioo.eventually_mem ht).mono fun σ hσ =>
        (R.grad σ (Ioo_subset_Icc_self hσ) x hx).symm)).deriv

theorem field_parts :
    M.oneField T j R = primary M j δ + R.R + Osc.fast P.modes δ + R.L := by
  funext σ y
  rw [M.oneField_eq T j P R]
  simp only [Pi.add_apply,Pi.smul_apply,fast_eq,P.eval]
  rfl

end NavierStokes.Harmonic
