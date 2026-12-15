module

public import NavierStokes.BoundaryDirection.WaveParts
public import NavierStokes.Remainder.LayerNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniform unweighted and wall-distance-weighted norms of the two residuals -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave NormalOuter Layers

variable {d : ℕ} {c : ℝ}

theorem continuous_time_jet {F : SpaceTime d → Point d} (h : ContDiff ℝ ∞ F)
    (j : ℕ) (t : ℝ) : Continuous (fun x => iteratedDeriv j (fun s => F (s,x)) t) := by
  induction j generalizing F with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact h.continuous.comp (continuous_const.prodMk continuous_id)
  | succ j ih =>
    let G := fun z => fderiv ℝ F z (1,0)
    have hd (x : Point d) : deriv (fun s => F (s,x)) = fun s => G (s,x) :=
      funext fun s => (ReturnMotion.time_partial (G := sectionAt F)
        (h.differentiable (by simp) (s,x))).deriv
    simp_rw [iteratedDeriv_succ',hd]
    exact ih ((h.fderiv_right (by simp)).clm_apply contDiff_const)

theorem odd_norms [NeZero d] (D : Domain d) (hc : 0 < c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {k : ℕ} {B δ : ℝ} {R : ℝ → SpaceTime d → Point d},
      0 ≤ B → δ ∈ Ioc 0 1 → ContDiff ℝ ∞ R.uncurry →
      (∀ θ t, ∀ x ∈ D.carrier, JetBound k (fun r => R θ (r,x)) t
        (B*(δ*Real.sqrt δ) + B*(Real.sqrt δ)⁻¹*envelope D c δ x)) →
      (∀ t θ, ∀ j ≤ k, lpNorm (fun x => iteratedDeriv j (fun r => R θ (r,x)) t) 2 D.bulk ≤ L*B) ∧
      ∀ t, lpNorm (fun x => D.wallDist x • R (t/δ^2) (t,x)) 2 D.bulk ≤ L*B*δ := by
  obtain ⟨C,hC,h⟩ := D.layer_norms hc
  refine ⟨2*C,by positivity,?_⟩
  intro k B δ R hb hd hr he
  have hp := hd.1
  have hs := Real.sqrt_pos.mpr hp
  have hw := Real.sqrt_le_one.mpr hd.2
  have hu := (mul_le_of_le_one_right hp.le hw).trans hd.2
  constructor
  · intro t θ j hj
    have hi := h (A:=B*(δ*Real.sqrt δ)) (B:=B*(Real.sqrt δ)⁻¹) hp
      (by positivity) (by positivity) (continuous_time_jet (slice_smooth hr θ) j t)
      (fun x hx => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact he θ t x hx j hj)
    refine hi.1.trans ?_
    rw [mul_assoc B (Real.sqrt δ)⁻¹,inv_mul_cancel₀ hs.ne',mul_one]
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right hb hu) le_rfl)
      hC.le).trans (le_of_eq (by ring))
  intro t
  have hi := h (A:=B*(δ*Real.sqrt δ)) (B:=B*(Real.sqrt δ)⁻¹) hp
    (by positivity) (by positivity) (section_smooth (slice_smooth hr (t/δ^2)) t).continuous
    (fun x hx => (he _ t x hx).base)
  refine hi.2.trans ?_
  rw [mul_right_comm _ δ (Real.sqrt δ),mul_assoc B (Real.sqrt δ)⁻¹,inv_mul_cancel₀ hs.ne',mul_one]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hp.le hw) hb) le_rfl) hC.le).trans (le_of_eq (by ring))

theorem higher_norms [NeZero d] (D : Domain d) (hc : 0 < c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {B δ : ℝ} {R : SpaceTime d → Point d},
      0 ≤ B → δ ∈ Ioc 0 1 → ContDiff ℝ ∞ R →
      (∀ t, ∀ x ∈ D.carrier, ‖R (t,x)‖ ≤ B*δ + B*δ⁻¹*envelope D c δ x) →
      ∀ t, lpNorm (sectionAt R t) 2 D.bulk ≤ L*B*(Real.sqrt δ)⁻¹ ∧
        lpNorm (fun x => D.wallDist x • R (t,x)) 2 D.bulk ≤ L*B*Real.sqrt δ := by
  obtain ⟨C,hC,h⟩ := D.layer_norms hc
  refine ⟨2*C,by positivity,?_⟩
  intro B δ R hb hd hr he t
  have hp := hd.1
  have hs := Real.sqrt_pos.mpr hp
  have hw := Real.sqrt_le_one.mpr hd.2
  have hu := hd.2.trans ((one_le_inv₀ hs).mpr hw)
  have hv : δ ≤ Real.sqrt δ := (Real.le_sqrt hp.le hp.le).mpr (by nlinarith [hd.2])
  have hi := h hp (mul_nonneg hb hp.le) (mul_nonneg hb (inv_nonneg.mpr hp.le))
    (section_smooth hr t).continuous (he t)
  constructor
  · refine hi.1.trans ?_
    rw [mul_assoc B δ⁻¹,show δ⁻¹*Real.sqrt δ = (Real.sqrt δ)⁻¹ by
      rw [show δ⁻¹ = ((Real.sqrt δ)^2)⁻¹ by rw [Real.sq_sqrt hp.le]]; field_simp]
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu hb) le_rfl)
      hC.le).trans (le_of_eq (by ring))
  refine hi.2.trans ?_
  rw [mul_assoc B δ⁻¹,inv_mul_cancel₀ hp.ne',mul_one]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hv hb) le_rfl)
    hC.le).trans (le_of_eq (by ring))

end NavierStokes.BoundaryDirection
