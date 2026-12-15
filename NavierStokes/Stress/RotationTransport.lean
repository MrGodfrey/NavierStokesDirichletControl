module

public import NavierStokes.Stress.RotationEstimate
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

abbrev Split (B : Data D (Ioo a b) Q) (U : Field 3) :=
  ∀ i, Projected D a b (Osc.mixed U (B.W i).A)

theorem split_exists (B : Data D (Ioo a b) Q) (hu : Regular U)
    (hw : ∀ t ∈ Icc a b, EqOn (U t) 0 (frontier D.carrier)) :
    Nonempty (Split B U) :=
  ⟨fun i => Classical.choice (mixed_load (B.W i) hu
    (fun s hs => hw s (Ioo_subset_Icc_self hs))).project⟩

variable (F : Split B U)

def mixCorrection : FourierSum 3 Index where
  F i := (F i).V
  g i θ := -periodicPrimitive (aFactor i) θ
  smooth i := (F i).smooth
  trig i := by simpa only [neg_one_mul] using (aFactor_trig i).primitive_spec.1.scale (-1)

theorem aFactor_zero (i : Index) : avg (aFactor i) = 0 :=
  avg_wave_ne (n := (tone i : ℤ)) (by exact_mod_cast (show tone i ≠ 0 from (freq_pos i.1).ne')) (sign i)

theorem mixCorrection_deriv (i : Index) (θ : ℝ) :
    deriv ((mixCorrection F).g i) θ = -aFactor i θ := by
  have h := ((aFactor_trig i).primitive_spec.2.2 θ).neg.deriv
  rw [aFactor_zero,sub_zero] at h
  exact h

def mixingPressure (δ : ℝ) : Scalar 3 := fun t x =>
  ∑ i, -aFactor i (angle δ t) • (F i).q t x

theorem mixingPressure_smooth (δ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (mixingPressure F δ)) := by
  change ContDiff ℝ ∞ (fun z : SpaceTime 3 => ∑ i, -aFactor i (angle δ z.1) • (F i).q z.1 z.2)
  exact ContDiff.sum fun i _ =>
    ((aFactor_trig i).smooth.comp ((angle_smooth δ).comp contDiff_fst)).neg.smul (F i).pressure

theorem mixing_identity (δ t : ℝ) (x : Point 3) :
    oscillation (mixCorrection F) t (angle δ t) x + gradient (mixingPressure F δ t) x =
      -Osc.mixed U (spinSignal B δ) t x := by
  let r := fun i => -aFactor i (angle δ t)
  have hd (i : Index) := (scalar_slice (F i).pressure t).differentiable (by simp) x
  have hg : gradient (mixingPressure F δ t) x =
      ∑ i, r i • gradient ((F i).q t) x := by
    unfold gradient mixingPressure
    erw [fderiv_fun_sum (A := fun i => r i • (F i).q t)
      (fun i _ => (hd i).const_smul _),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_const_smul (hd i),map_smul]
  rw [hg,oscillation,← Finset.sum_add_distrib,Osc.mixed,spinSignal,Data.A,
    mixed_synthesis _ (fun i => Regular.slice (B.W i).smooth _),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ = -(aFactor i (angle δ t) • Osc.mixed U (B.W i).A t x)
  rw [mixCorrection_deriv,(F i).split,smul_add,neg_add]
  simp [mixCorrection,r]

theorem mixCorrection_div (δ t : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    Piola.div (fast (mixCorrection F) δ t) x = 0 :=
  synthesis_div _ (A := fun i => (F i).V t) (fun i => (F i).smooth.slice t)
    (fun i => solenoidal_div ((F i).div t) hx)

theorem mixCorrection_tangent (δ t : ℝ) {x : Point 3} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,fast (mixCorrection F) δ t x⟫ = 0 := by
  simp only [fast,Osc.synthesis,mixCorrection,inner_sum,real_inner_smul_right,
    fun i => (F i).tangent t x hx,mul_zero,Finset.sum_const_zero]

end
end NavierStokes.Stress.Rotation
