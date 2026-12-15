module

public import NavierStokes.Stress.RotationHeat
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

variable {F : Split B U} (S : B.Layer T a b (mixCorrection F) δ C κ)
    (P : UnitTorque D Q p)

def base (ε : ℝ) : Field 3 := U + ε⁻¹ • Z S

def extra (F : Split B U) (P : UnitTorque D Q p) (δ ε : ℝ) : Field 3 :=
  ε⁻¹ • fast (mixCorrection F) δ + fast (B.correction P) δ

def extFlow (ε : ℝ) : Field 3 := base S ε + extra F P δ ε

def trial (ε : ℝ) : Field 3 := extFlow S P ε + ε⁻¹ • S.L

def potential (ε : ℝ) (q : Scalar 3) : Scalar 3 :=
  fun s => q s + ε⁻¹ • (mixingPressure F δ s - heatPotential S s) -
    δ⁻¹ • kinetic (Z S s)

theorem base_regular (ε : ℝ) (hu : Regular U) : Regular (base S ε) :=
  regular_add hu (regular_scale (Z_regular S) _)

theorem extra_regular (F : Split B U) (P : UnitTorque D Q p) (δ ε : ℝ) :
    Regular (extra F P δ ε) :=
  regular_add (regular_scale (fast_smooth _ _) _) (fast_smooth _ _)

theorem extFlow_regular (ε : ℝ) (hu : Regular U) : Regular (extFlow S P ε) :=
  regular_add (base_regular S ε hu) (extra_regular F P δ ε)

theorem trial_regular (ε : ℝ) (hu : Regular U) : Regular (trial S P ε) :=
  regular_add (extFlow_regular S P ε hu) (regular_scale S.layer _)

theorem potential_smooth (ε : ℝ) {q : Scalar 3} (hq : ContDiff ℝ ∞ q.uncurry) :
    ContDiff ℝ ∞ (Function.uncurry (potential S ε q)) := by
  have hz : ContDiff ℝ ∞ (Function.uncurry (Z S)) := Z_regular S
  exact (hq.add ((contDiff_const (c := ε⁻¹)).smul ((mixingPressure_smooth F δ).sub
    (heatPotential_smooth S)))).sub ((contDiff_const (c := δ⁻¹)).smul
      ((contDiff_const (c := (2:ℝ)⁻¹)).mul (hz.inner ℝ hz)))

theorem potential_grad (ε : ℝ) {q : Scalar 3} (hq : ContDiff ℝ ∞ q.uncurry)
    (t : ℝ) (x : Point 3) :
    gradient (potential S ε q t) x = gradient (q t) x +
      ε⁻¹ • (gradient (mixingPressure F δ t) x - gradient (heatPotential S t) x) -
      δ⁻¹ • gradient (kinetic (Z S t)) x := by
  have h₁ := scalar_slice hq t
  have h₂ := scalar_slice (mixingPressure_smooth F δ) t
  have h₃ := scalar_slice (heatPotential_smooth S) t
  have h₄ := kinetic_smooth ((Z_regular S).slice t)
  have h₅ := (h₂.sub h₃).const_smul ε⁻¹
  erw [potential,grad_sub (h₁.add h₅) (h₄.const_smul δ⁻¹),grad_add h₁ h₅,
    grad_scale (h₂.sub h₃),grad_sub h₂ h₃,grad_scale h₄]

theorem base_identity (hε : ε^2 = δ) (hu : Regular U) {q : Scalar 3}
    (hq : ContDiff ℝ ∞ q.uncurry) (ht : t ∈ Ioo a b) {x : Point 3} (hx : x ∈ D.carrier)
    (he : D.pointNS U q t x = assemble f t x) :
    D.pointNS (base S ε) (potential S ε q) t x = inputForce S ε f (t,x) +
      ε⁻¹ • (Osc.mixed U S.R t x - oscillation (mixCorrection F) t (angle δ t) x) := by
  have h₀ := Z_regular S
  have h₁ := regular_scale h₀ ε⁻¹
  have hz : Osc.transport (Z S) t x - gradient (kinetic (Z S t)) x =
      impulse S (t,x) := by
    rw [impulse_eq S (Ioo_subset_Icc_self ht) hx,kinetic_cross (h₀.slice t)]
    rfl
  rw [pointNS_eq,base,heat_add_field hu h₁ t hx,heat_scale h₀ _ t hx,Z_heat S ht hx,
    transport_add hu h₁,transport_scale h₀,inv_pow,hε,mixed_scale h₀,potential_grad S _ hq,
    show Osc.mixed U (Z S) t x = _ from mixed_add (spinSignal_regular B δ) S.repair U t x,
    ← neg_eq_iff_eq_neg.mpr (mixing_identity F δ t x)]
  simp only [inputForce,Pi.add_apply,Pi.smul_apply,singleForce,vectorForce,Function.uncurry,
    ← he,pointNS_eq,← hz,smul_add,smul_sub,smul_neg,atTime]
  abel


def smallTransport (ε t : ℝ) (x : Point 3) :=
  Osc.transport (extFlow S P ε) t x - Osc.transport (base S ε) t x

def smallHeat (δ ε t : ℝ) (x : Point 3) :=
  ε⁻¹ • (δ^2 • slowHeat D (mixCorrection F) t (angle δ t) x) +
    δ^2 • slowHeat D (B.correction P) t (angle δ t) x

def smallTorque (t : ℝ) (x : Point 3) :=
  (δ⁻¹ * wallMoment D p (Z S t) - B.pulseMoment p t (angle δ t)) • P.P x

def bulkError (ε t : ℝ) (x : Point 3) :=
  ε⁻¹ • Osc.mixed U S.R t x + smallTransport S P ε t x +
    smallHeat (F := F) P δ ε t x + smallTorque S P t x

theorem extra_heat (δ : ℝ) (hδ : 0 < δ) (hp : p ∈ tangentMotions D field) (h : B.Cancels p f)
    (ε t : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    Osc.heat D (extra F P δ ε) t x = ε⁻¹ • oscillation (mixCorrection F) t (angle δ t) x -
      (moment D f t p + B.pulseMoment p t (angle δ t)) • P.P x + smallHeat (F := F) P δ ε t x := by
  rw [extra,heat_add_field (regular_scale (fast_smooth _ _) _) (fast_smooth _ _) t hx,
    heat_scale (fast_smooth _ _) _ t hx,fast_heat _ _ hδ _ hx,fast_heat _ _ hδ _ hx,
    B.correction_identity P hp h,smallHeat,smul_add,neg_smul]
  abel

theorem bulk_identity (hε : ε^2 = δ) (hδ : 0 < δ)
    (hp : p ∈ tangentMotions D field) (h : B.Cancels p f)
    (hu : Regular U) {q : Scalar 3} (hq : ContDiff ℝ ∞ q.uncurry)
    (ht : t ∈ Ioo a b) {x : Point 3} (hx : x ∈ D.carrier)
    (he : D.pointNS U q t x = assemble f t x) :
    D.pointNS (extFlow S P ε) (potential S ε q) t x =
      assemble (torqueFree S P ε f) t x + bulkError S P ε t x := by
  have ht' := Ioo_subset_Icc_self ht
  rw [torqueFree_eq S P hp ht',eq_sub_iff_add_eq.mpr (show _ + _ = _ from
    (base_identity S hε hu hq ht hx he).symm)]
  rw [bulkError,smallTorque,smallTransport,pointNS_eq,pointNS_eq,extFlow,
    heat_add_field (base_regular S ε hu) (extra_regular F P δ ε) t hx,
    extra_heat (F := F) P δ hδ hp h ε t hx]
  simp only [smul_sub,sub_smul,add_smul]
  abel

end
end NavierStokes.Stress.Rotation
