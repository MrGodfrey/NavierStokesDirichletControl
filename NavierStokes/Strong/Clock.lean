module

public import NavierStokes.Strong.Tools
import Mathlib.Tactic.Linarith

/-! # Affine changes of time preserving the initial instant -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

def dilate (a c t : ℝ) := c * t + (a-c*a)

variable {a b c t : ℝ}

@[simp] theorem dilate_start (a c : ℝ) : dilate a c a = a := by unfold dilate; ring

@[simp] theorem dilate_one (a t : ℝ) : dilate a 1 t = t := by unfold dilate; ring

theorem dilate_cancel (a t : ℝ) (hc : 0 < c) :
    dilate a c⁻¹ (dilate a c t) = t := by
  simp only [dilate,mul_add,mul_sub,inv_mul_cancel_left₀ hc.ne']
  ring

theorem dilate_mono (a : ℝ) (hc : 0 < c) : StrictMono (dilate a c) :=
  fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h hc) _

theorem dilate_continuous (a c : ℝ) : Continuous (dilate a c) := by unfold dilate; fun_prop

theorem dilate_maps (a b : ℝ) (hc : 0 < c) :
    MapsTo (dilate a c⁻¹) (Icc a (dilate a c b)) (Icc a b) := by
  intro t ht
  have h := dilate_mono a (inv_pos.mpr hc)
  exact ⟨by simpa using h.monotone ht.1,(h.monotone ht.2).trans_eq (dilate_cancel a b hc)⟩

theorem dilate_measure (a b : ℝ) (hc : 0 < c) :
    MeasurePreserving (dilate a c⁻¹) (timeMeasure a (dilate a c b))
      (ENNReal.ofReal c • timeMeasure a b) := by
  have hm : MeasurePreserving (fun t => c⁻¹*t) volume (ENNReal.ofReal c • volume) :=
    ⟨measurable_const_mul _,by rw [Real.map_volume_mul_left (inv_ne_zero hc.ne'),
      inv_inv,abs_of_pos hc]⟩
  have hd : MeasurePreserving (dilate a c⁻¹) volume (ENNReal.ofReal c • volume) :=
    ((measurePreserving_add_right volume (a-c⁻¹*a)).smul_measure _).comp hm
  have hpre : dilate a c⁻¹ ⁻¹' Ioo a b = Ioo a (dilate a c b) := by
    ext x
    have h := dilate_mono a (inv_pos.mpr hc)
    simpa only [mem_preimage,mem_Ioo,dilate_start,dilate_cancel _ _ hc] using
      and_congr (h.lt_iff_lt (a := a) (b := x))
        (h.lt_iff_lt (a := x) (b := dilate a c b))
  rw [timeMeasure, ← hpre,timeMeasure,← Measure.restrict_smul]
  exact hd.restrict_preimage measurableSet_Ioo

theorem dilate_ae (hc : 0 < c) {P : ℝ → Prop} (hp : ∀ᵐ s ∂timeMeasure a b, P s) :
    ∀ᵐ s ∂timeMeasure a (dilate a c b), P (dilate a c⁻¹ s) :=
  (dilate_measure a b hc).quasiMeasurePreserving.ae (Measure.ae_smul_measure hp _)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem dilate_memLp (hc : 0 < c) {f : ℝ → X} (hf : MemLp f 2 (timeMeasure a b)) :
    MemLp (fun t => c⁻¹ • f (dilate a c⁻¹ t)) 2 (timeMeasure a (dilate a c b)) :=
  ((hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    (dilate_measure a b hc)).const_smul _

theorem dilate_integral (hc : 0 < c) (ht : a ≤ t) (f : ℝ → X) :
    (∫ s in Ioc a t, c⁻¹ • f (dilate a c⁻¹ s)) = ∫ s in Ioc a (dilate a c⁻¹ t), f s := by
  have hl : a ≤ dilate a c⁻¹ t := by simpa using (dilate_mono a (inv_pos.mpr hc)).monotone ht
  rw [← intervalIntegral.integral_of_le ht,← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_smul]
  exact (intervalIntegral.smul_integral_comp_mul_add f _ _).trans
    (by rw [show c⁻¹ * a + (a-c⁻¹*a) = a from dilate_start a c⁻¹]; rfl)

end NavierStokes.Strong
