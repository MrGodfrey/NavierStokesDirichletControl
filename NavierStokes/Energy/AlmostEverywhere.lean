module

public import NavierStokes.Energy.StrongTimes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong continuity almost everywhere from the energy inequality

No differentiability in time or boundedness of the source is needed.
The right hand side of the energy increase may be any integrable work.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Energy

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {a b : ℝ} {u : ℝ → X} {q : ℝ → ℝ}

theorem real_polar (x y : X) :
    dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
  rw [dist_eq_norm, norm_sub_sq_real]
  ring

/-- Turn the work integral on [s,t] into a difference of primitives. -/
theorem integral_Ioc_split (hi : IntegrableOn q (Ioo a b)) {s t : ℝ} (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) :
    (∫ r in Ioc a s, q r) + (∫ r in Ioc s t, q r) = ∫ r in Ioc a t, q r := by
  have h₁ : IntervalIntegrable q volume a s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le has).mpr
      (hi.mono_set (Ioo_subset_Ioo le_rfl (hst.trans htb)))
  have h₂ : IntervalIntegrable q volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
      (hi.mono_set (Ioo_subset_Ioo has htb))
  rw [← intervalIntegral.integral_of_le has, ← intervalIntegral.integral_of_le hst,
    ← intervalIntegral.integral_of_le (has.trans hst)]
  exact intervalIntegral.integral_add_adjacent_intervals h₁ h₂

/-- k=2 in the standard normalization of the energy inequality. -/
theorem strong_ae (weak : ∀ y, ContinuousOn (fun x => ⟪u x, y⟫) (Icc a b))
    (k : ℝ) (hi : IntegrableOn q (Ioo a b))
    (initial : ∀ t ∈ Icc a b, ‖u t‖^2 ≤ ‖u a‖^2 + k * ∫ r in Ioc a t, q r)
    (later : ∀ᵐ s ∂volume.restrict (Ioo a b),
      ∀ t ∈ Icc s b, ‖u t‖^2 ≤ ‖u s‖^2 + k * ∫ r in Ioc s t, q r) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ContinuousWithinAt u (Icc a b) t := by
  let G := fun t => k * ∫ r in Ioc a t, q r
  have hG : ContinuousOn G (Icc a b) :=
    (intervalIntegral.continuousOn_primitive
      ((integrableOn_Icc_iff_integrableOn_Ioo (f := q)).mpr hi)).const_mul k
  have ha : G a = 0 := by simp [G]
  have bound (t : ℝ) (ht : t ∈ Icc a b) : ‖u t‖^2 - G t ≤ ‖u a‖^2 - G a := by
    rw [ha, sub_zero, sub_le_iff_le_add]
    exact initial t ht
  have count := countable_bad_good_times (E := fun x : X => ‖x‖^2)
    (P := fun x y => ⟪x, y⟫) real_polar weak hG bound
  filter_upwards [later, count.ae_notMem (volume.restrict (Ioo a b)),
      ae_restrict_mem measurableSet_Ioo] with s hs hnot hs'
  by_contra h
  refine hnot ⟨mem_Icc_of_Ioo hs', ?_, h⟩
  intro t ht
  have hq := integral_Ioc_split hi hs'.1.le ht.1 ht.2
  dsimp only [G]
  rw [← hq, mul_add]
  linarith only [hs t ht]

end NavierStokes.Energy
