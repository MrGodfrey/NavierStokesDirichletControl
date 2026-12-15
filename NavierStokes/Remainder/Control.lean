module

public import NavierStokes.Remainder.Rate
public import NavierStokes.Remainder.Average
public import NavierStokes.Remainder.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The strong estimate on the smoothing time scale and on the final quiet interval -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {P : ℝ → H →L[ℝ] H}


variable {K R M : ℝ}

theorem Dominated.fast (h : Dominated i N R K) (hb : FastBounds i B f P a b δ C)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hk : 0 ≤ K) (hle : δ*K ≤ 1)
    (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hab : a ≤ b) (hw : Evolution i N B a b 0 f w d g)
    (hpre : ∀ t ∈ Ioo a b, ‖w t‖ < R) :
    δ^2 * ‖w b‖^2 ≤ (1 + 2*(C+1)^2) * (∫ t in a..b, ‖w t‖^2) + δ^2 * (2*C^2) := by
  refine average_from_zero hab (by positivity) (by positivity) (by positivity)
    (by simp [hw.initial]) (hw.form_ac hc hi hab) (fun _ _ => sq_nonneg _) ?_
  filter_upwards [hw.form_rate hc hi hab,hw.adjoint,hw.equation,ae_restrict_mem measurableSet_Ioo]
    with t hp hq he ht
  rw [hp.deriv]
  refine (h.rate hδ (hpre _ ht).le hq he (hb.force t ht) (hb.drift t ht _)).trans ?_
  gcongr

theorem Dominated.terminal (h : Dominated i N R K)
    (hc : IsCompactOperator i) (hi : Function.Injective i)
    (has : a ≤ s) (hsb : s < b) (hw : Evolution i N B a b x f w d g)
    (hpre : ∀ t ∈ Ioo a b, ‖w t‖ ≤ R)
    (hf : ∀ t ∈ Ioo s b, f t = 0) (hb : ∀ t ∈ Ioo s b, ∀ v, ‖B t v‖ ≤ M * ‖v‖) :
    (b-s) * ‖w b‖^2 ≤ (1 + (b-s)*(2*(M+K)^2)) * (∫ t in a..b, ‖w t‖^2) := by
  have hh := hw.restrict has hsb.le le_rfl
  have hρ := sub_pos.mpr hsb
  have hder : ∀ᵐ t ∂timeMeasure s b,
      (b-s)*deriv (fun t => ‖w t‖^2) t ≤ 0 + (b-s)*(2*(M+K)^2) * ‖w t‖^2 := by
    filter_upwards [hh.form_rate hc hi hsb.le,hh.adjoint,hh.equation,ae_restrict_mem measurableSet_Ioo]
      with t hp hq he ht
    have hz : ‖f t‖ ≤ 0 := by rw [hf t ht,norm_zero]
    have hu := h.unscaled (hpre t (Ioo_subset_Ioo has le_rfl ht)) hq he hz (hb t ht _)
    rw [hp.deriv,zero_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hρ.le
    simpa using hu
  have ha : b-(b-s) ≤ s := by linarith
  have hh' := ac_average hsb.le hρ (by positivity) le_rfl ha (by simp)
    (hh.form_ac hc hi hsb.le) (fun _ _ => sq_nonneg _) hder
  rw [mul_zero,add_zero] at hh'
  refine hh'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact intervalIntegral.integral_mono_interval has hsb.le le_rfl
    (ae_of_all _ fun _ => sq_nonneg _) (hw.form_ac hc hi (has.trans hsb.le)).continuousOn.intervalIntegrable

end NavierStokes.Remainder
