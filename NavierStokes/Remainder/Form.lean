module

public import NavierStokes.Remainder.Evolution
import Mathlib.Tactic.Linarith

/-!
# The form energy is absolutely continuous along a strong trajectory

Use the full Stokes identity on each prefix. No classical derivative
in the form space is needed.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder.Evolution

open Stokes Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b t : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    (h : Evolution i N B a b x f w d g)
    (hc : IsCompactOperator i) (hi : Function.Injective i)

include h in
theorem work_integrable (hab : a ≤ b) :
    IntervalIntegrable (fun t => 2 * ⟪d t,g t⟫) volume a b := by
  have hj := ((sq_interval (h.rate.add h.elliptic) hab).sub (sq_interval h.rate hab)).sub
    (sq_interval h.elliptic hab)
  apply hj.congr
  intro t _
  simp only [Pi.add_apply,norm_add_sq_real]
  ring

include h hc hi

theorem form_primitive (ht : t ∈ Icc a b) :
    ‖w t‖^2 = ‖x‖^2 + ∫ s in a..t, 2 * ⟪d s,g s⟫ := by
  have hu := h.stokes.maximal hc hi (h.rate.add h.elliptic) ht
  have had := (sq_interval h.rate (ht.1.trans ht.2)).mono_set
    (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
  have hag := (sq_interval h.elliptic (ht.1.trans ht.2)).mono_set
    (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
  have haf := (sq_interval (h.rate.add h.elliptic) (ht.1.trans ht.2)).mono_set
    (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
  have he : (fun s => 2 * ⟪d s,g s⟫) =
      fun s => ‖(d+g) s‖^2 - ‖d s‖^2 - ‖g s‖^2 := by
    funext s
    rw [Pi.add_apply,norm_add_sq_real]
    ring
  rw [he,intervalIntegral.integral_sub (haf.sub had) hag,intervalIntegral.integral_sub haf had]
  simp only [sub_add_cancel_left,Pi.neg_apply,norm_neg] at hu
  linarith only [hu]

theorem form_ac (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t => ‖w t‖^2) a b := by
  have h₀ : AbsolutelyContinuousOnInterval (fun _ => ‖x‖^2) a b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  apply (h₀.add (primitive_ac (h.work_integrable hab))).congr
  rw [uIcc_of_le hab]
  exact fun _ ht => (h.form_primitive hc hi ht).symm

theorem form_rate (hab : a ≤ b) :
    ∀ᵐ t ∂timeMeasure a b, HasDerivAt (fun s => ‖w s‖^2) (2 * ⟪d t,g t⟫) t := by
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [(h.work_integrable hab).ae_hasDerivAt_integral] with t ht hm
  apply ((ht (Icc_subset_uIcc (Ioo_subset_Icc_self hm)) a left_mem_uIcc).const_add
    (‖x‖^2)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hm.1 hm.2] with s hs using h.form_primitive hc hi hs

end NavierStokes.Remainder.Evolution
