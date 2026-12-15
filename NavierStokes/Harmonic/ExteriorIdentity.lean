module

public import NavierStokes.Harmonic.ExteriorHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cancellation in the physical exterior equation

The first correction is a Helmholtz projection followed by integration
in the fast angle. Its fast derivative cancels the transport of the
primary wave. The repair itself is a harmonic gradient. -/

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

variable (P : EdgeCancel M j G s t)
    (R : M.oneResponse T s t j P.modes δ C κ) (α : ι → Smooth ℝ)

def waveRemainder (P : EdgeCancel M j G s t) (δ : ℝ) (α : ι → Smooth ℝ) : Osc.Field 3 :=
  fun τ => deriv (α j.1).val τ • Osc.fast P.modes δ τ +
    (α j.1).val τ • δ^2 • P.g (τ/δ^2) • linearForce G P.V τ

def remainder : Osc.Field 3 :=
  fun τ => waveRemainder P δ α τ +
    (deriv (α j.1).val τ • R.L τ + (α j.1).val τ • linearForce G R.L τ) +
    (α j.1).val τ • Osc.mixed G.slice R.R τ

theorem remainder_smooth : ContDiff ℝ ∞ (remainder P R α).uncurry := by
  have ht : ContDiff ℝ ∞ (fun z : SpaceTime 3 => deriv (α j.1).val z.1) :=
    (ContDiff.deriv' ((α j.1).regular.of_le (by simp : ∞+1 ≤ ∞))).comp contDiff_fst
  have ha : ContDiff ℝ ∞ (fun z : SpaceTime 3 => (α j.1).val z.1) :=
    (α j.1).regular.comp contDiff_fst
  have hf : ContDiff ℝ ∞ (Osc.fast P.modes δ).uncurry := fast_smooth P.modes δ
  have hc : ContDiff ℝ ∞ (fun z : SpaceTime 3 => P.g (z.1/δ^2)) :=
    P.trig.smooth.comp (contDiff_fst.div_const _)
  have hm : ContDiff ℝ ∞ (Osc.mixed G.slice R.R).uncurry :=
    (show Regular G.slice from G.smooth).mixed R.repair
  unfold Function.uncurry
  simp only [remainder,waveRemainder,Pi.add_apply,Pi.smul_apply]
  exact (((ht.smul hf).add (ha.smul ((hc.smul (linearForce_smooth G P.smooth)).const_smul (δ^2)))).add
    ((ht.smul R.layer).add (ha.smul (linearForce_smooth G R.layer)))).add (ha.smul hm)

def exteriorPressure (τ : ℝ) : Point 3 → ℝ :=
  atTime (scalarHeat (frequencyPotential M α j δ)) τ +
    deriv (α j.1).val τ • R.P τ +
    (α j.1).val τ • (atTime (Osc.dt 3 ⟨R.P.uncurry,R.potential⟩) τ +
      tone M j δ τ • P.q τ)

private theorem press_smul {f : Point 3 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ContDiff ℝ ∞ (c • f) := hf.const_smul c

private theorem press_add {f g : Point 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (f+g) := hf.add hg

theorem exteriorPressure_smooth (τ : ℝ) : ContDiff ℝ ∞ (exteriorPressure P R α τ) :=
  press_add (press_add (atTime_smooth (scalarHeat (frequencyPotential M α j δ)) τ)
    (press_smul (scalar_slice R.potential τ) (deriv (α j.1).val τ)))
    (press_smul (press_add (atTime_smooth (Osc.dt 3 ⟨R.P.uncurry,R.potential⟩) τ)
      (press_smul (scalar_slice P.pressure τ) (tone M j δ τ))) ((α j.1).val τ))

theorem exteriorGradient (τ : ℝ) (x : Point 3) :
    gradient (exteriorPressure P R α τ) x =
      gradient (atTime (scalarHeat (frequencyPotential M α j δ)) τ) x +
      deriv (α j.1).val τ • gradient (R.P τ) x +
      (α j.1).val τ • (gradient (atTime (Osc.dt 3 ⟨R.P.uncurry,R.potential⟩) τ) x +
        tone M j δ τ • gradient (P.q τ) x) := by
  have h₁ := atTime_smooth (scalarHeat (frequencyPotential M α j δ)) τ
  have h₂ := scalar_slice R.potential τ
  have h₃ := atTime_smooth (Osc.dt 3 ⟨R.P.uncurry,R.potential⟩) τ
  have h₄ := scalar_slice P.pressure τ
  have h₅ := press_add h₃ (press_smul h₄ (tone M j δ τ))
  unfold exteriorPressure
  erw [grad_add (press_add h₁ (press_smul h₂ _)) (press_smul h₅ _),
    grad_add h₁ (press_smul h₂ _),grad_scale h₂,grad_scale h₅,grad_add h₃ (press_smul h₄ _),
    grad_scale h₄]

set_option maxHeartbeats 600000 in
theorem exterior_identity (hd : 0 < δ) (ht : τ ∈ Ioo s t) {x : Point 3} (hx : x ∈ D.carrier) :
    linearForce G (modulate (α j.1).val (M.oneField T j R)) τ x =
      gradient (exteriorPressure P R α τ) x +
      Smoothing.pulse 2 (frequencyInput M α j δ) τ x + remainder P R α τ x := by
  have h₁ := primary_smooth M j δ
  have h₂ : Regular R.R := R.repair
  have h₃ := fast_smooth P.modes δ
  have h₄ : Regular R.L := R.layer
  have h₅ := regular_add h₁ h₂
  have ha := ((α j.1).regular.differentiable (by simp) τ).hasDerivAt
  have he := primary_force M j G α δ τ hx
  rw [linear_modulate h₁ ha G hx,P.split τ (Ioo_subset_Icc_self ht) x] at he
  rw [field_parts P R,linear_modulate (regular_add (regular_add h₅ h₃) h₄) ha G hx,
    linear_add (regular_add h₅ h₃) h₄ G τ hx,linear_add h₅ h₃ G τ hx,
    linear_add h₁ h₂ G τ hx,fast_force P hd τ hx,linearForce_eq G R.R τ hx,
    repair_rate P R ht hx,exteriorGradient P R α τ x,R.grad τ (Ioo_subset_Icc_self ht) x hx]
  simp only [Pi.add_apply,Pi.smul_apply,remainder,waveRemainder,smul_add,neg_smul,smul_neg] at he ⊢
  rw [eq_sub_of_add_eq' he]
  abel

end NavierStokes.Harmonic
