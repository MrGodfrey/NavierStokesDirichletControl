module

public import NavierStokes.Layers.FourierLinear
import Mathlib.Tactic.Ring

/-! # Radial tails and zero-mean periodic primitives -/

@[expose] public section
noncomputable section

open Set MeasureTheory Complex Filter
open scoped ContDiff Topology

namespace NavierStokes.Layers

variable {f g : Profile} {a : Osc}

theorem Cell.decay (h : Cell f) (θ : ℝ) :
    Tendsto (fun z => f z θ) atTop (𝓝 0) := by
  induction h with
  | basic n h =>
    have k := Complex.continuous_re.continuousAt.tendsto.comp (h.decay.mul_const (phase n θ))
    simp only [zero_mul,Complex.zero_re,Function.comp_def] at k
    exact k
  | add _ _ ih ik => simpa using ih.add ik

theorem Cell.integrable (h : Cell f) (θ : ℝ) :
    IntegrableOn (fun z => f z θ) (Ioi 0) := by
  induction h with
  | basic n h => exact reCLM.integrable_comp (h.integrable.mul_const (phase n θ))
  | add _ _ ih ik => exact ih.add ik

theorem Cell.tail (h : Cell f) : ∃ g, Cell g ∧ dz g = -f := by
  induction h with
  | @basic n g h =>
    obtain ⟨w,hw,he,_⟩ := h.tail
    refine ⟨_,.basic n hw,funext fun z => funext fun θ => ?_⟩
    unfold dz
    rw [mode_deriv n hw]
    change mode n (deriv w) z θ = -mode n g z θ
    simp [wave,mode,(he z).deriv]
  | add _ _ ih ik =>
    obtain ⟨g,hg,he⟩ := ih
    obtain ⟨v,hv,hd⟩ := ik
    exact ⟨_,hg.add hv,by rw [dz_add hg hv,he,hd]; ext; simp [add_comm]⟩

theorem radial_tail_exists :
    ∃ L : Profile →ₗ[ℝ] Profile, ∀ f, Cell f → Cell (L f) ∧ dz (L f) = -f := by
  let P (f g : Profile) := Cell g ∧ dz g = -f
  have hz : P 0 0 := ⟨.zero,by ext; simp [dz]⟩
  have ha {f g u v} (h : P f g) (k : P u v) : P (f+u) (g+v) := by
    refine ⟨h.1.add k.1,?_⟩
    change dz (fun z θ => g z θ + v z θ) = _
    rw [dz_add h.1 k.1,h.2,k.2]
    ext; simp [add_comm]
  have hs (r : ℝ) {f g} (h : P f g) : P (r • f) (r • g) := by
    exact ⟨h.1.scale r,by rw [dz_scale h.1,h.2,smul_neg]⟩
  obtain ⟨L,hL⟩ := linear_selector P hz ha hs
  exact ⟨L,fun f hf => hL f hf.tail⟩

def radialTail := Classical.choose radial_tail_exists

theorem Cell.radialTail_spec (hf : Cell f) : Cell (radialTail f) ∧ dz (radialTail f) = -f :=
  Classical.choose_spec radial_tail_exists f hf

theorem Cell.tail_integral (hf : Cell f) (θ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ s in Ioi z, f s θ) = radialTail f z θ := by
  obtain ⟨hg,he⟩ := hf.radialTail_spec
  have hd (s) : HasDerivAt (fun s => -radialTail f s θ) (f s θ) s := by
    have d := ((hg.radial θ).differentiable (by simp) s).hasDerivAt.neg
    change HasDerivAt _ (-dz (radialTail f) s θ) _ at d
    rw [he] at d
    simp only [Pi.neg_apply,neg_neg] at d
    exact d
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hd s)
    ((hf.integrable θ).mono_set (Ioi_subset_Ioi hz)) (hg.decay θ).neg]
  simp

theorem Trig.primitive (h : Trig a) :
    ∃ b, Trig b ∧ avg b = 0 ∧ ∀ θ, HasDerivAt b (a θ - avg a) θ := by
  induction h with
  | basic n u =>
    by_cases hn : n = 0
    · subst n
      refine ⟨_, .const 0,avg_const 0,fun θ => ?_⟩
      rw [avg_wave]
      simpa [wave,phase] using hasDerivAt_const θ (0:ℝ)
    · refine ⟨_,.basic n (u/(n*I)),avg_wave_ne hn _,fun θ => ?_⟩
      have hne : (n:ℂ)*I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) I_ne_zero
      rw [avg_wave_ne hn,sub_zero]
      simpa only [div_mul_cancel₀ u hne] using wave_deriv n (u/(n*I)) θ
  | add h k ih ik =>
    obtain ⟨b,hb,hm,he⟩ := ih
    obtain ⟨c,hc,hn,hd⟩ := ik
    refine ⟨_,hb.add hc,by rw [avg_add hb.smooth.continuous hc.smooth.continuous,hm,hn,add_zero],
      fun θ => ?_⟩
    rw [avg_add h.smooth.continuous k.smooth.continuous]
    convert (he θ).add (hd θ) using 1
    ring

theorem primitive_exists :
    ∃ L : Osc →ₗ[ℝ] Osc, ∀ a, Trig a →
      Trig (L a) ∧ avg (L a) = 0 ∧ ∀ θ, HasDerivAt (L a) (a θ - avg a) θ := by
  let P (a b : Osc) := Trig a ∧ Trig b ∧ avg b = 0 ∧
    ∀ θ, HasDerivAt b (a θ - avg a) θ
  have hz : P 0 0 := ⟨.const 0,.const 0,avg_const 0,fun θ => by
    simp [avg]⟩
  have ha {a g b v} (h : P a g) (k : P b v) : P (a+b) (g+v) := by
    refine ⟨h.1.add k.1,h.2.1.add k.2.1,?_,fun θ => ?_⟩
    · exact (avg_add h.2.1.smooth.continuous k.2.1.smooth.continuous).trans
        (by rw [h.2.2.1,k.2.2.1,add_zero])
    · change HasDerivAt _ (a θ + b θ - avg (fun θ => a θ + b θ)) _
      rw [avg_add h.1.smooth.continuous k.1.smooth.continuous]
      convert (h.2.2.2 θ).add (k.2.2.2 θ) using 1
      ring
  have hs (r : ℝ) {a g} (h : P a g) : P (r • a) (r • g) := by
    refine ⟨h.1.scale r,h.2.1.scale r,(avg_mul r g).trans (by rw [h.2.2.1,mul_zero]),
      fun θ => ?_⟩
    change HasDerivAt _ (r * a θ - avg (fun θ => r * a θ)) _
    rw [avg_mul,← mul_sub]
    exact (h.2.2.2 θ).const_mul r
  obtain ⟨L,hL⟩ := linear_selector P hz ha hs
  refine ⟨L,fun a ha => (hL a ?_).2⟩
  obtain ⟨g,hg⟩ := ha.primitive
  exact ⟨g,ha,hg⟩

def periodicPrimitive := Classical.choose primitive_exists

theorem Trig.primitive_spec (h : Trig a) :
    Trig (periodicPrimitive a) ∧ avg (periodicPrimitive a) = 0 ∧
      ∀ θ, HasDerivAt (periodicPrimitive a) (a θ - avg a) θ :=
  Classical.choose_spec primitive_exists a h

end NavierStokes.Layers
