module

public import NavierStokes.Linear.Existence
public import NavierStokes.Energy.GraphTestStage
import Mathlib.Tactic.Linarith

/-!
# Reflection of a strong flow in time
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Linear

open Strong Stokes

def reflect (a b t : ℝ) := a + b - t

variable {a b t : ℝ}

@[simp] theorem reflect_left (a b : ℝ) : reflect a b a = b := by simp [reflect]
@[simp] theorem reflect_right (a b : ℝ) : reflect a b b = a := by simp [reflect]
@[simp] theorem reflect_twice (a b t : ℝ) : reflect a b (reflect a b t) = t :=
  sub_sub_cancel _ _

theorem reflect_mem (ht : t ∈ Icc a b) : reflect a b t ∈ Icc a b := by
  unfold reflect
  constructor <;> linarith only [ht.1,ht.2]

theorem reflect_continuous (a b : ℝ) : Continuous (reflect a b) :=
  continuous_const.sub continuous_id

theorem reflect_time (a b : ℝ) :
    MeasurePreserving (reflect a b) (timeMeasure a b) (timeMeasure a b) := by
  have he : (fun t : ℝ => a + b - t) ⁻¹' Ioo a b = Ioo a b := by
    ext r
    simp only [mem_preimage,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have h := (volume.measurePreserving_sub_left (a+b)).restrict_preimage
    (measurableSet_Ioo (a := a) (b := b))
  rwa [he] at h

theorem reflect_ae {P : ℝ → Prop} (h : ∀ᵐ r ∂timeMeasure a b, P r) :
    ∀ᵐ r ∂timeMeasure a b, P (reflect a b r) :=
  (reflect_time a b).quasiMeasurePreserving.ae h

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {x : V} {f d : ℝ → H} {w : ℝ → V}
    {B : ℝ → V →L[ℝ] H}

theorem Solution.reflected_ac (h : Solution i B a b x f w d) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t => i (w (reflect a b t))) a b := by
  have h0 : AbsolutelyContinuousOnInterval (fun _ => i (w b)) a b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  have hd := h.strong.rate.comp_measurePreserving (reflect_time a b)
  have hi : IntervalIntegrable (d ∘ reflect a b) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hd.integrable (by norm_num))
  apply (h0.sub (Energy.Galerkin.primitive_ac hi)).congr
  rw [uIcc_of_le hab]
  intro t ht
  have ht' := reflect_mem ht
  have h₁ := h.strong.integrable hab
  have h₂ := h₁.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht'))
  have he := intervalIntegral.integral_interval_sub_left h₁ h₂
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le ht'.1] at he
  change i (w b) - (∫ r in a..t, d (a+b-r)) = i (w (reflect a b t))
  rw [intervalIntegral.integral_comp_sub_left,add_sub_cancel_left,
    h.strong.primitive b (right_mem_Icc.mpr hab),h.strong.primitive _ ht']
  change _ - (∫ r in reflect a b t..b, d r) = _
  rw [← he]
  abel

variable [CompleteSpace H]

theorem Solution.reflected_derivative (h : Solution i B a b x f w d) (hab : a ≤ b) :
    ∀ᵐ t ∂timeMeasure a b, HasDerivAt (fun r => i (w (reflect a b r)))
      (-d (reflect a b t)) t := by
  filter_upwards [reflect_ae (h.strong.derivative hab)] with t ht
  have hr : HasDerivAt (reflect a b) (-1) t := (hasDerivAt_id' t).const_sub (a+b)
  simpa only [neg_one_smul,Function.comp_def] using ht.scomp t hr

end NavierStokes.Linear
