module

public import NavierStokes.Stress.RotationWall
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

theorem aFactor_trig (i : Index) : Trig (aFactor i) := .basic _ _

variable (B : Data D I Q) (δ : ℝ)

def spinPulseFactor (i : Index) : Smooth (SpaceTime 3) :=
  ⟨fun z => aFactor i (angle δ z.1),
    (aFactor_trig _).smooth.comp ((angle_smooth δ).comp contDiff_fst)⟩

def spinOscillate (f : Index → Smooth (SpaceTime 3)) := ∑ i, spinPulseFactor δ i * f i

theorem spinOscillate_inside {f : Index → Smooth (SpaceTime 3)} {U : Set (SpaceTime 3)}
    (hf : ∀ i, Inside U (f i)) : Inside U (spinOscillate δ f) := by
  apply Inside.sum
  intro i
  have h : Supported (tsupport (f i).val) (spinPulseFactor δ i * f i) :=
    tsupport_mul_subset_right (f := (spinPulseFactor δ i : Smooth (SpaceTime 3)).val) (g := (f i).val)
  exact ⟨h.compact (hf i).1,Set.Subset.trans h (hf i).2⟩

theorem spinOscillate_at (f : Index → Smooth (SpaceTime 3)) (t : ℝ) :
    atTime (spinOscillate δ f) t =
      fun x => ∑ i, aFactor i (angle δ t) • atTime (f i) t x := by
  funext x
  simp only [atTime,spinOscillate,map_sum,map_mul,smul_eq_mul]
  rfl

theorem spinOscillate_grad (f : Index → Smooth (SpaceTime 3)) (t : ℝ) (x : Point 3) :
    gradient (atTime (spinOscillate δ f) t) x =
      ∑ i, aFactor i (angle δ t) • gradient (atTime (f i) t) x := by
  have hd (i) := (atTime_smooth (f i) t).differentiable (by simp) x
  rw [spinOscillate_at]
  unfold gradient
  erw [fderiv_fun_sum (A := fun i => aFactor i (angle δ t) • atTime (f i) t)
    (fun i _ => (hd i).const_smul _),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_const_smul (hd i),map_smul]

def spinSignal : Field 3 := fun t => B.A t (angle δ t)

theorem spinSignal_regular : Regular (spinSignal B δ) := by
  change ContDiff ℝ ∞ (fun z : SpaceTime 3 =>
    ∑ i, aFactor i (angle δ z.1) • (B.W i).A z.1 z.2)
  exact ContDiff.sum fun i _ => ((aFactor_trig i).smooth.comp
    ((angle_smooth δ).comp contDiff_fst)).smul (B.W i).smooth

theorem spinSignal_field (t : ℝ) (x : Point 3) :
    spinSignal B δ t x = gradient (atTime (spinOscillate δ (fun i => (B.W i).φ)) t) x +
      atTime (spinOscillate δ (fun i => (B.W i).H)) t x • axis 2 := by
  rw [spinOscillate_grad,spinOscillate_at,Finset.sum_smul,← Finset.sum_add_distrib]
  change (∑ i, aFactor i (angle δ t) • (B.W i).A t x) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [(B.W i).field,smul_add,smul_eq_mul,mul_smul]

def spinInjected := scalarHeat (spinOscillate δ (fun i => (B.W i).H))

theorem spinInjected_inside : Inside (I ×ˢ Q) (spinInjected B δ) :=
  heat_inside (spinOscillate_inside δ fun i => (B.W i).input)

def spinSignalPressure := scalarHeat (spinOscillate δ (fun i => (B.W i).φ))

theorem spinSignal_heat (t : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    heat D (spinSignal B δ) t x = gradient (atTime (spinSignalPressure B δ) t) x +
      atTime (spinInjected B δ) t x • axis 2 :=
  heat_wave (spinSignal_regular B δ) (spinSignal_field B δ) t hx


theorem spinSignal_div (t : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    Piola.div (spinSignal B δ t) x = 0 := B.A_div _ _ hx

theorem spinSignal_tangent (t : ℝ) {x : Point 3} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,spinSignal B δ t x⟫ = 0 := B.A_tangent _ _ hx

theorem spinSignal_solenoidal (t : ℝ) : D.SmoothSolenoidal (spinSignal B δ t) := by
  have hs := (spinSignal_regular B δ).slice t
  exact ⟨hs.contDiffOn,fun x hx => by
    rw [← Piola.div_coords (hs.differentiable (by simp) x)]
    exact spinSignal_div B δ t hx⟩

theorem spinSignal_size (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier,
      size (spinSignal B δ t) x ≤ M := by
  choose C hC hc using fun i => (aFactor_trig i).bounded
  choose R hR hr using fun i => size_bound D a b (U := (B.W i).A) (B.W i).smooth
  refine ⟨∑ i, C i * R i,Finset.sum_nonneg (fun i _ => mul_nonneg (hC i) (hR i)),?_⟩
  intro δ t ht x hx
  apply (size_synthesis (fun i => aFactor i (angle δ t))
    (A := fun i => (B.W i).A t) (fun i => Regular.slice (B.W i).smooth t) x).trans
  exact Finset.sum_le_sum fun i _ => mul_le_mul (hc i _) (hr i t ht x hx)
    (size_nonneg _ _) (hC i)

end
end NavierStokes.Stress.Rotation
