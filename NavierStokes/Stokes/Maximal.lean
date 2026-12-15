module

public import NavierStokes.Stokes.Identity
import Mathlib.Tactic.Linarith

/-!
# The strong solution estimates on every time window
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Stokes.StrongSolution

open Energy Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {a b s t : ℝ} {x : V} {f d : ℝ → H} {w : ℝ → V}

theorem restrict (h : StrongSolution i a b x f w d)
    (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) : StrongSolution i s t (w s) f w d := by
  have hm : timeMeasure s t ≤ timeMeasure a b :=
    Measure.restrict_mono_set _ (Ioo_subset_Ioo ha hb)
  refine ⟨rfl,h.continuous.mono (Icc_subset_Icc ha hb),h.rate.mono_measure hm,?_,
    ae_mono hm h.equation⟩
  have hab := ha.trans (hst.trans hb)
  intro r hr
  have hr' := (Icc_subset_Icc ha hb) hr
  have hs : s ∈ Icc a b := ⟨ha,hst.trans hb⟩
  have hi := h.integrable hab
  have he := intervalIntegral.integral_interval_sub_left
    (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hr')))
    (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hs)))
  rw [intervalIntegral.integral_of_le hr'.1,intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_of_le hr.1] at he
  rw [h.primitive r hr', h.primitive s hs,← he, add_assoc,add_sub_cancel]

variable [CompleteSpace V] [CompleteSpace H] (hc : IsCompactOperator i) (hi : Function.Injective i)

include hc hi in
theorem maximal (h : StrongSolution i a b x f w d)
    (hf : MemLp f 2 (timeMeasure a b)) (ht : t ∈ Icc a b) :
    ‖w t‖^2 + (∫ r in a..t, ‖d r‖^2) + (∫ r in a..t, ‖(d-f) r‖^2) =
      ‖x‖^2 + ∫ r in a..t, ‖f r‖^2 := by
  have hm : timeMeasure a t ≤ timeMeasure a b :=
    Measure.restrict_mono_set _ (Ioo_subset_Ioo le_rfl ht.2)
  have k := h.restrict le_rfl ht.1 ht.2
  have g := hf.mono_measure hm
  have he := k.energy hc hi g ht.1
  rwa [norm_sq_interval k.rate ht.1,norm_sq_interval (k.rate.sub g) ht.1,
    norm_sq_interval g ht.1,h.initial] at he

include hc hi in
theorem form_interval (h : StrongSolution i a b x f w d)
    (hf : MemLp f 2 (timeMeasure a b)) (ht : t ∈ Icc a b) :
    ‖w t‖^2 ≤ ‖x‖^2 + ∫ r in a..t, ‖f r‖^2 := by
  rw [← h.maximal hc hi hf ht]
  exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1
    (fun r _ => sq_nonneg ‖d r‖))).trans (le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg ht.1 (fun r _ => sq_nonneg _)))

include hc hi in
theorem form_bound (h : StrongSolution i a b x f w d)
    (hf : MemLp f 2 (timeMeasure a b)) (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖hf.toLp f‖ ^ 2 := by
  have hb := ht.1.trans ht.2
  rw [norm_sq_interval hf hb]
  exact (h.form_interval hc hi hf ht).trans (add_le_add_right
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun _ => sq_nonneg _) (sq_interval hf hb)) _)

include hc hi in
theorem derivative_bound (h : StrongSolution i a b x f w d)
    (hf : MemLp f 2 (timeMeasure a b)) (hab : a ≤ b) :
    ‖h.rate.toLp d‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖hf.toLp f‖ ^ 2 := by
  rw [← h.energy hc hi hf hab]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

include hc hi in
theorem unique {u : ℝ → V} {e : ℝ → H} (h : StrongSolution i a b x f w d)
    (k : StrongSolution i a b x f u e) (hab : a ≤ b) :
    EqOn w u (Icc a b) ∧ d =ᵐ[timeMeasure a b] e := by
  have hk := h.sub k
  rw [sub_self,sub_self] at hk
  have hf : MemLp (0 : ℝ → H) 2 (timeMeasure a b) := MemLp.zero
  constructor
  · intro t ht
    have he := hk.form_bound hc hi hf ht
    norm_num [sq_nonpos_iff,sub_eq_zero] at he
    exact he
  · have he := hk.derivative_bound hc hi hf hab
    norm_num [sq_nonpos_iff,-Lp.norm_toLp] at he
    have hz := hk.rate.coeFn_toLp
    rw [he] at hz
    filter_upwards [hz,Lp.coeFn_zero H 2 (timeMeasure a b)] with t ht ht'
    exact sub_eq_zero.mp (ht.symm.trans ht')

end NavierStokes.Stokes.StrongSolution
