module

public import NavierStokes.Equations.Targets
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Translation of open and half-open time intervals

The weak equations are integrated over open intervals, while the energy
inequalities use half-open intervals. We retain the given endpoints in
both cases without changing representatives of the paths.
-/

@[expose] public section

namespace NavierStokes.TimeShift

noncomputable section

open Set MeasureTheory

variable {a b : ℝ} (h : ℝ)

theorem mem_Icc {t : ℝ} : t-h ∈ Icc a b ↔ t ∈ Icc (a+h) (b+h) :=
  and_congr le_sub_iff_add_le sub_le_iff_le_add

theorem mem_Ioo {t : ℝ} : t-h ∈ Ioo a b ↔ t ∈ Ioo (a+h) (b+h) :=
  and_congr lt_sub_iff_add_lt sub_lt_iff_lt_add

theorem preserves_time (a b : ℝ) :
    MeasurePreserving (MeasurableEquiv.subRight h)
      (timeMeasure (a+h) (b+h)) (timeMeasure a b) := by
  have hpre : (fun t => t-h) ⁻¹' Ioo a b = Ioo (a+h) (b+h) := Set.ext fun _ => mem_Ioo h
  rw [timeMeasure, ← hpre]
  exact (measurePreserving_sub_right volume h).restrict_preimage measurableSet_Ioo

theorem preserves_Ioc (a b : ℝ) :
    MeasurePreserving (MeasurableEquiv.subRight h)
      (volume.restrict (Ioc (a+h) (b+h))) (volume.restrict (Ioc a b)) := by
  have hpre : (fun t => t-h) ⁻¹' Ioc a b = Ioc (a+h) (b+h) :=
    Set.ext fun _ => and_congr lt_sub_iff_add_lt sub_le_iff_le_add
  rw [← hpre]
  exact (measurePreserving_sub_right volume h).restrict_preimage measurableSet_Ioc

theorem ae {P : ℝ → Prop} (hp : ∀ᵐ t ∂timeMeasure a b, P t) :
    ∀ᵐ t ∂timeMeasure (a+h) (b+h), P (t-h) :=
  (preserves_time h a b).quasiMeasurePreserving.ae hp

theorem memLp {E : Type*} [NormedAddCommGroup E] {p : ENNReal} {f : ℝ → E}
    (hf : MemLp f p (timeMeasure a b)) :
    MemLp (fun t => f (t-h)) p (timeMeasure (a+h) (b+h)) :=
  hf.comp_measurePreserving (preserves_time h a b)

theorem integrable {f : ℝ → ℝ} (hf : Integrable f (timeMeasure a b)) :
    Integrable (fun t => f (t-h)) (timeMeasure (a+h) (b+h)) :=
  ((preserves_time h a b).integrable_comp hf.aestronglyMeasurable).mpr hf

theorem integral (a b : ℝ) (f : ℝ → ℝ) :
    (∫ t, f (t-h) ∂timeMeasure (a+h) (b+h)) = ∫ t, f t ∂timeMeasure a b :=
  (preserves_time h a b).integral_comp' f

theorem integral_Ioc (a b : ℝ) (f : ℝ → ℝ) :
    (∫ t in Ioc (a+h) (b+h), f (t-h)) = ∫ t in Ioc a b, f t :=
  (preserves_Ioc h a b).integral_comp' f

theorem continuousWithinAt {E : Type*} [TopologicalSpace E] {f : ℝ → E} {t : ℝ}
    (hf : ContinuousWithinAt f (Icc a b) t) :
    ContinuousWithinAt (fun r => f (r-h)) (Icc (a+h) (b+h)) (t+h) := by
  have h' : ContinuousWithinAt f (Icc a b) ((t+h)-h) := by rwa [add_sub_cancel_right]
  exact h'.comp (f := fun x => x-h) ((continuous_id.sub continuous_const).continuousWithinAt)
    (fun _ hx => (mem_Icc h).mpr hx)

end
end NavierStokes.TimeShift
