module

public import NavierStokes.BoundaryLocal.DriftJet
public import NavierStokes.BoundaryLocal.MassJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Rescaled smooth ramps and their derivative bounds -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

variable {a h t σ : ℝ}

def ramp (a h t : ℝ) := Real.smoothTransition (h⁻¹ * (t-a))

theorem ramp_smooth (a h : ℝ) : ContDiff ℝ ∞ (ramp a h) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem ramp_left (hh : 0 < h) (ht : t ≤ a) : ramp a h t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht))

theorem ramp_right (hh : 0 < h) (ht : a+h ≤ t) : ramp a h t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_inv_mul_iff₀ hh).mpr (by linarith))

theorem ramp_deriv_support (hh : 0 < h) : tsupport (deriv (ramp a h)) ⊆ Icc a (a+h) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra he
  rcases not_and_or.mp he with hl | hr
  · have hn : ramp a h =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (lt_of_not_ge hl)] with s hs using ramp_left hh hs.le
    exact ht (hn.deriv_eq.trans (deriv_const _ _))
  have hn : ramp a h =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [lt_mem_nhds (lt_of_not_ge hr)] with s hs using ramp_right hh hs.le
  exact ht (hn.deriv_eq.trans (deriv_const _ _))

theorem transition_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t, JetBound k Real.smoothTransition t C := by
  obtain ⟨C,_,hc⟩ := JetBound.compact (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition)
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) k
  refine ⟨max C 1,le_max_right _ _,fun t => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact (hc t ht).mono (le_max_left _ _)
  rcases not_and_or.mp ht with hl | hr
  · refine (JetBound.zero_fun k t (zero_le_one.trans (le_max_right C 1))).congr ?_
    filter_upwards [gt_mem_nhds (lt_of_not_ge hl)] with s hs
    exact (Real.smoothTransition.zero_of_nonpos hs.le).symm
  have ho : JetBound k (fun _ : ℝ => (1:ℝ)) t (max C 1) := by
    cases k with
    | zero => exact JetBound.zero (by simp)
    | succ k =>
      refine JetBound.succ (by simp) ?_
      rw [show deriv (fun _ : ℝ => (1:ℝ)) = 0 from funext fun z => deriv_const _ _]
      exact JetBound.zero_fun k t (zero_le_one.trans (le_max_right C 1))
  refine ho.congr ?_
  filter_upwards [lt_mem_nhds (lt_of_not_ge hr)] with s hs
  exact (Real.smoothTransition.one_of_one_le hs.le).symm

theorem ramp_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {σ h : ℝ}, 0 < σ → σ ≤ 1 → σ ≤ h →
      ∀ a t, JetBound k (ramp a h) t (C * σ⁻¹^k) := by
  obtain ⟨C,hC,hc⟩ := transition_bound k
  refine ⟨C,hC,?_⟩
  intro σ h hσ hs hh a t j hj
  have hp := hσ.trans_le hh
  have hr := hc (h⁻¹*(t-a)) j hj
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hr
  change ‖iteratedFDeriv ℝ j
    (fun s => (fun z => Real.smoothTransition (h⁻¹*z)) (s-a)) t‖ ≤ _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_comp_sub_const j (fun z : ℝ => Real.smoothTransition (h⁻¹*z)) a,
    iteratedDeriv_comp_const_mul (n := j) (f := Real.smoothTransition)
      (Real.smoothTransition.contDiff : ContDiff ℝ j Real.smoothTransition),
    norm_mul,norm_pow,Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul hr ((pow_le_pow_left₀ (by positivity) (inv_anti₀ hσ hh) j).trans
      (pow_le_pow_right₀ ((one_le_inv₀ hσ).mpr hs) hj)) (by positivity)
        (zero_le_one.trans hC)

end NavierStokes.Linear.Boundary
