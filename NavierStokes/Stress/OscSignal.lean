module

public import NavierStokes.Stress.OscHeat
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers

variable {ι : Type} [Fintype ι] (n : ι → ℕ) (w : ι → Wave D I Q j) (δ : ℝ)

def angle (δ t : ℝ) := t / δ^2

theorem angle_smooth : ContDiff ℝ ∞ (angle δ) :=
  contDiff_id.div_const _

def pulseFactor (i : ι) : Smooth (SpaceTime d) :=
  ⟨fun z => cosine (n i) (angle δ z.1),
    (cosine_trig _).smooth.comp ((angle_smooth δ).comp contDiff_fst)⟩

def oscillate (f : ι → Smooth (SpaceTime d)) := ∑ i, pulseFactor n δ i * f i

theorem oscillate_inside {f : ι → Smooth (SpaceTime d)} {U : Set (SpaceTime d)}
    (hf : ∀ i, Inside U (f i)) : Inside U (oscillate n δ f) := by
  apply Inside.sum
  intro i
  have h : Supported (tsupport (f i).val) (pulseFactor n δ i * f i) :=
    tsupport_mul_subset_right (f := (pulseFactor n δ i : Smooth (SpaceTime d)).val) (g := (f i).val)
  exact ⟨h.compact (hf i).1,Set.Subset.trans h (hf i).2⟩

theorem oscillate_at (f : ι → Smooth (SpaceTime d)) (t : ℝ) :
    atTime (oscillate n δ f) t =
      fun x => ∑ i, cosine (n i) (angle δ t) • atTime (f i) t x := by
  funext x
  simp only [atTime,oscillate,map_sum,map_mul,smul_eq_mul]
  rfl

theorem oscillate_grad (f : ι → Smooth (SpaceTime d)) (t : ℝ) (x : Point d) :
    gradient (atTime (oscillate n δ f) t) x =
      ∑ i, cosine (n i) (angle δ t) • gradient (atTime (f i) t) x := by
  have hd (i) := (atTime_smooth (f i) t).differentiable (by simp) x
  rw [oscillate_at]
  unfold gradient
  erw [fderiv_fun_sum (A := fun i => cosine (n i) (angle δ t) • atTime (f i) t)
    (fun i _ => (hd i).const_smul _),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_const_smul (hd i),map_smul]

def signal : Field d := fun t => mainWave n w t (angle δ t)

theorem signal_regular : Regular (signal n w δ) := by
  change ContDiff ℝ ∞ (fun z : SpaceTime d =>
    ∑ i, cosine (n i) (angle δ z.1) • (w i).A z.1 z.2)
  exact ContDiff.sum fun i _ => ((cosine_trig (n i)).smooth.comp
    ((angle_smooth δ).comp contDiff_fst)).smul (w i).smooth

theorem signal_field (t : ℝ) (x : Point d) :
    signal n w δ t x = gradient (atTime (oscillate n δ (fun i => (w i).φ)) t) x +
      atTime (oscillate n δ (fun i => (w i).H)) t x • axis j := by
  rw [oscillate_grad,oscillate_at,Finset.sum_smul,← Finset.sum_add_distrib]
  change (∑ i, cosine (n i) (angle δ t) • (w i).A t x) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [(w i).field,smul_add,smul_eq_mul,mul_smul]

def injected := scalarHeat (oscillate n δ (fun i => (w i).H))

theorem injected_inside : Inside (I ×ˢ Q) (injected n w δ) :=
  heat_inside (oscillate_inside n δ fun i => (w i).input)

def signalPressure := scalarHeat (oscillate n δ (fun i => (w i).φ))

theorem signal_heat (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    heat D (signal n w δ) t x = gradient (atTime (signalPressure n w δ) t) x +
      atTime (injected n w δ) t x • axis j :=
  heat_wave (signal_regular n w δ) (signal_field n w δ) t hx

theorem solenoidal_div {A : Point d → Point d} (h : D.SmoothSolenoidal A)
    {x : Point d} (hx : x ∈ D.carrier) : Piola.div A x = 0 := by
  rw [Piola.div,Piola.tr_eq_sum]
  simp only [coordinate_deriv (closure_diff_at h.smooth hx)]
  exact h.div x hx

theorem synthesis_div (c : ι → ℝ) {A : ι → Point d → Point d}
    (h : ∀ i, ContDiff ℝ ∞ (A i)) {x : Point d} (hz : ∀ i, Piola.div (A i) x = 0) :
    Piola.div (synthesis c A) x = 0 := by
  have hd (i) := (h i).differentiable (by simp) x
  unfold Piola.div synthesis
  erw [fderiv_fun_sum (A := fun i => c i • A i) (fun i _ => (hd i).const_smul _)]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [fderiv_const_smul (hd i) (c i),map_smul,show Piola.tr _ = 0 from hz i,smul_zero]

theorem signal_div (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    Piola.div (signal n w δ t) x = 0 :=
  synthesis_div (fun i => cosine (n i) (angle δ t)) (A := fun i => (w i).A t)
    (fun i => Regular.slice (w i).smooth _) fun i =>
      solenoidal_div ((w i).spatial t).solenoidal hx

theorem signal_tangent (t : ℝ) {x : Point d} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,signal n w δ t x⟫ = 0 := by
  simp only [signal,mainWave,cosineSum,inner_sum,real_inner_smul_right,
    fun i => (w i).tangent t x hx,mul_zero,Finset.sum_const_zero]

end
end NavierStokes.Stress.Osc
