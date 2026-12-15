module

public import NavierStokes.Harmonic.Skin
public import NavierStokes.Stress.RotationHeat
public import NavierStokes.Three.ExteriorLayerAdmissible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Product rules for the time modulated linearized equation -/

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

variable {U Y : Osc.Field 3} {r : ℝ → ℝ}

def modulate (r : ℝ → ℝ) (U : Osc.Field 3) : Osc.Field 3 :=
  fun τ => r τ • U τ

theorem modulate_smooth (hr : ContDiff ℝ ∞ r) (hu : Regular U) :
    Regular (modulate r U) :=
  (hr.comp contDiff_fst).smul (show ContDiff ℝ ∞ U.uncurry from hu)

theorem modulate_mixed (hu : Regular U) (G : Background 3) (r : ℝ → ℝ)
    (τ : ℝ) (x : Point 3) :
    Osc.mixed G.slice (modulate r U) τ x = r τ • Osc.mixed G.slice U τ x :=
  mixed_scale hu G.slice (r τ) τ x

theorem heat_modulate (hu : Regular U) {dr : ℝ} (hr : HasDerivAt r dr τ)
    {x : Point 3} (hx : x ∈ D.carrier) :
    Osc.heat D (modulate r U) τ x = dr • U τ x + r τ • Osc.heat D U τ x := by
  have h := ((regular_time hu x).differentiable (by simp) τ).hasDerivAt
  rw [← heat_scale hu (r τ) τ hx,Osc.heat,Osc.heat]
  rw [show deriv (fun σ => modulate r U σ x) τ = _ from (hr.smul h).deriv,
    show deriv (fun σ => (r τ • U) σ x) τ = _ from (h.const_smul (r τ)).deriv]
  change _ - D.vectorLaplace (r τ • U τ) x = _ + (_ - D.vectorLaplace (r τ • U τ) x)
  abel

theorem linear_modulate (hu : Regular U) {dr : ℝ} (hr : HasDerivAt r dr τ)
    (G : Background 3) {x : Point 3} (hx : x ∈ D.carrier) :
    linearForce G (modulate r U) τ x = dr • U τ x + r τ • linearForce G U τ x := by
  rw [linearForce_eq G _ τ hx,linearForce_eq G U τ hx,heat_modulate hu hr hx,
    modulate_mixed hu,smul_add,add_assoc]

theorem linear_add (hu : Regular U) (hy : Regular Y)
    (G : Background 3) (τ : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    linearForce G (U+Y) τ x = linearForce G U τ x + linearForce G Y τ x := by
  rw [linearForce_eq G _ τ hx,linearForce_eq G U τ hx,linearForce_eq G Y τ hx,
    heat_add_field hu hy τ hx,mixed_add hu hy]
  abel

def tone (M : Exterior D Q ι) (j : ι × Bool) (δ τ : ℝ) :=
  Layers.wave (M.n j.1) (Exterior.unit j.2) (τ/δ^2)

def primary (M : Exterior D Q ι) (j : ι × Bool) (δ : ℝ) : Osc.Field 3 :=
  modulate (tone M j δ) (fun _ => M.A j)

theorem primary_smooth (M : Exterior D Q ι) (j : ι × Bool) (δ : ℝ) :
    Regular (primary M j δ) :=
  modulate_smooth ((Layers.Trig.basic (M.n j.1) (Exterior.unit j.2)).smooth.comp
    (contDiff_id.div_const _)) ((M.smooth j).comp contDiff_snd)

def edge (M : Exterior D Q ι) (j : ι × Bool) (G : Background 3) :=
  Osc.mixed G.slice (fun _ => M.A j)

theorem edge_smooth (M : Exterior D Q ι) (j : ι × Bool) (G : Background 3) :
    Regular (edge M j G) :=
  (show Regular G.slice from G.smooth).mixed ((M.smooth j).comp contDiff_snd)

abbrev EdgeCancel (M : Exterior D Q ι) (j : ι × Bool) (G : Background 3) (s t : ℝ) :=
  Cancels D s t (M.n j.1) (Exterior.unit j.2) (edge M j G)

end NavierStokes.Harmonic
