module

public import NavierStokes.Layers.FourierCell
import Mathlib.Tactic.Ring

/-! # Solvability of the periodic half-line heat problem in finite modes -/

@[expose] public section
noncomputable section

open Set MeasureTheory Complex
open scoped ContDiff

namespace NavierStokes.Layers

variable {f g : ℝ → ℝ → ℝ} {a : ℝ → ℝ}

def dz (f : ℝ → ℝ → ℝ) (z θ : ℝ) := deriv (fun x => f x θ) z

theorem dz_add (hf : Cell f) (hg : Cell g) :
    dz (fun z θ => f z θ + g z θ) = fun z θ => dz f z θ + dz g z θ := by
  funext z θ
  exact (((hf.radial θ).differentiable (by simp) z).hasDerivAt.add
    ((hg.radial θ).differentiable (by simp) z).hasDerivAt).deriv

theorem Cell.dz_mem (hf : Cell f) : Cell (dz f) := by
  induction hf with
  | @basic n w h =>
    rw [show dz (mode n w) = mode n (deriv w) from funext fun z => funext fun θ => congrFun (mode_deriv n h θ) z]
    exact basic n h.derivative
  | add h k ih ik => rw [dz_add h k]; exact ih.add ik

theorem heat_add (hf : Cell f) (hg : Cell g) (z θ : ℝ) :
    heat (fun z θ => f z θ + g z θ) z θ = heat f z θ + heat g z θ := by
  have h := ((((hf.section_trig z).smooth.differentiable (by simp)) θ).hasDerivAt.add
    (((hg.section_trig z).smooth.differentiable (by simp)) θ).hasDerivAt).deriv
  change deriv (f z + g z) θ - dz (dz (fun z θ => f z θ + g z θ)) z θ =
    deriv (f z) θ - dz (dz f) z θ + (deriv (g z) θ - dz (dz g) z θ)
  rw [h,dz_add hf hg,dz_add hf.dz_mem hg.dz_mem]
  ring

theorem Cell.particular (hf : Cell f) :
    ∃ g, Cell g ∧ (∀ z θ, heat g z θ = -f z θ) ∧ Moment f (avg (g 0)) := by
  induction hf with
  | basic n h =>
    obtain ⟨g,hg,he⟩ := h.quadratic (pole n)
    exact ⟨mode n g,.basic _ hg,mode_heat n hg he,mode_moment n hg h he⟩
  | add _ _ ih ik =>
    obtain ⟨g,hg,he,hm⟩ := ih
    obtain ⟨w,hw,hd,hn⟩ := ik
    refine ⟨_, hg.add hw,fun z θ => ?_,(hm.add hn).eq ?_⟩
    · rw [heat_add hg hw,he,hd,neg_add]
    · exact (avg_add (hg.section_trig 0).smooth.continuous
        (hw.section_trig 0).smooth.continuous).symm

theorem Trig.homogeneous (ha : Trig a) :
    ∃ g, Cell g ∧ (∀ z θ, heat g z θ = 0) ∧ ∀ θ, g 0 θ = a θ - avg a := by
  induction ha with
  | basic n u =>
    by_cases hn : n = 0
    · subst n
      refine ⟨_,.zero, by simp [heat],?_⟩
      intro θ
      rw [avg_wave]
      simp [wave,phase]
    · obtain ⟨g,hg,h0,he⟩ := homogeneous_mode hn u
      refine ⟨_,.basic n hg,he,fun θ => ?_⟩
      rw [mode,h0,avg_wave_ne hn,sub_zero]
  | add h k ih ik =>
    obtain ⟨g,hg,he,hm⟩ := ih
    obtain ⟨w,hw,hd,hn⟩ := ik
    refine ⟨_,hg.add hw,fun z θ => ?_,fun θ => ?_⟩
    · rw [heat_add hg hw,he,hd,add_zero]
    · rw [hm,hn,avg_add h.smooth.continuous k.smooth.continuous]
      ring

theorem Cell.solve (hf : Cell f) (ha : Trig a) (hm : Moment f (avg a)) :
    ∃ g, Cell g ∧ (∀ z θ, heat g z θ = -f z θ) ∧ g 0 = a := by
  obtain ⟨g,hg,he,hg0⟩ := hf.particular
  obtain ⟨w,hw,hd,hw0⟩ := (ha.sub (hg.section_trig 0)).homogeneous
  refine ⟨_,hg.add hw,fun z θ => ?_,funext fun θ => ?_⟩
  · rw [heat_add hg hw,he,hd,add_zero]
  · rw [hw0,avg_sub ha.smooth.continuous (hg.section_trig 0).smooth.continuous,
      ← hg0.value,hm.value]
    ring

theorem Cell.heat_moment (hg : Cell g) :
    Moment (fun z θ => -heat g z θ) (avg (g 0)) := by
  induction hg with
  | @basic n w h =>
    let f := fun z => deriv (deriv w) z - pole n^2 * w z
    have hf : Damped f := h.derivative.derivative.sub (h.scale _)
    have he (z) : HasDerivAt (deriv w) (pole n^2 * w z + f z) z := by
      rw [show pole n^2 * w z + f z = deriv (deriv w) z by unfold f; ring]
      exact (h.derivative.smooth.differentiable (by simp) z).hasDerivAt
    simp only [mode_heat n h he,neg_neg]
    exact mode_moment n h hf he
  | add h k ih ik =>
    rw [avg_add (h.section_trig 0).smooth.continuous (k.section_trig 0).smooth.continuous]
    simp only [heat_add h k,neg_add]
    exact ih.add ik

theorem Cell.solvable_iff (hf : Cell f) (ha : Trig a) :
    (∃ g, Cell g ∧ (∀ z θ, heat g z θ = -f z θ) ∧ g 0 = a) ↔
      (∫ z in Ioi 0, z * avg (f z)) = avg a := by
  constructor
  · rintro ⟨g,hg,he,rfl⟩
    simpa only [he,neg_neg] using hg.heat_moment.value
  · intro he
    obtain ⟨g,_,_,hm⟩ := hf.particular
    exact hf.solve ha (hm.eq (hm.value.symm.trans he))

end NavierStokes.Layers
