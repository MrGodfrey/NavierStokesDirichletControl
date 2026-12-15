module

public import NavierStokes.Pressure.TimeMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cancellation of an interface in the weak equation

The data A and B are scalar. In the momentum equation, A is the
space integral of the tested residual and B is the pairing of the
velocity with the time-dependent vector test.
-/

@[expose] public section

namespace NavierStokes.Pressure

open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {a b c δ : ℝ} {A B : ℝ → ℝ}

namespace Profile

variable (p : Profile)

theorem subtract_trace (hac : a < c) (hcb : c < b) (hB : ContinuousOn B (Icc a b))
    (hδ : 0 < δ) (hl : δ < c-a) (hr : δ < b-c) :
    (∫ t in Ioo a b, deriv (p.mask c δ) t * B t) =
      ∫ t in Ioo (c-δ) (c+δ), deriv (p.mask c δ) t * (B t - B c) := by
  have hd := (p.mask_smooth c δ).continuous_deriv (by simp)
  have h₁ : IntegrableOn (fun t => deriv (p.mask c δ) t * B t) (Ioo a b) :=
    ((hd.continuousOn.mul hB).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h₂ : IntegrableOn (fun t => deriv (p.mask c δ) t * B c) (Ioo a b) :=
    ((hd.mul continuous_const).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  let F := fun t => deriv (p.mask c δ) t * (B t - B c)
  have hz (t : ℝ) (ht : t ∉ Ioo (c-δ) (c+δ)) : F t = 0 := by
    simp only [F, p.deriv_off hδ ht,zero_mul]
  have hi : Ioo (c-δ) (c+δ) ⊆ Ioo a b := Ioo_subset_Ioo (by linarith) (by linarith)
  have he : (∫ t in Ioo a b, F t) = ∫ t in Ioo (c-δ) (c+δ), F t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hz t (fun h => ht (hi h)))).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
  change _ = ∫ t in Ioo (c-δ) (c+δ), F t
  rw [← he]
  simp only [F,mul_sub]
  rw [integral_sub h₁ h₂, integral_mul_const,p.deriv_total hac hcb hδ hl hr,zero_mul,sub_zero]

theorem derivative_limit (hac : a < c) (hcb : c < b) (hB : ContinuousOn B (Icc a b)) :
    Tendsto (fun δ => ∫ t in Ioo a b, deriv (p.mask c δ) t * B t)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := p.deriv_bound
  have hc : ContinuousAt B c := hB.continuousAt (Icc_mem_nhds hac hcb)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr,hnear⟩ := Metric.continuousAt_iff.mp hc (ε/(4*C)) (by positivity)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (lt_min hr (lt_min (sub_pos.mpr hac) (sub_pos.mpr hcb))))] with δ hδ hsmall
  obtain ⟨hdr,hsmall'⟩ := lt_min_iff.mp hsmall
  obtain ⟨hl,hr'⟩ := lt_min_iff.mp hsmall'
  change 0 < δ at hδ
  rw [dist_zero_right,p.subtract_trace hac hcb hB hδ hl hr']
  have hb (t : ℝ) (ht : t ∈ Ioo (c-δ) (c+δ)) :
      ‖deriv (p.mask c δ) t * (B t - B c)‖ ≤ C / δ * (ε/(4*C)) := by
    have htr : dist t c < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [norm_mul]
    exact mul_le_mul (hbound _ _ _ hδ) (by rw [← dist_eq_norm]; exact (hnear htr).le)
      (norm_nonneg _) (by positivity)
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top hb).trans_lt ?_
  rw [Real.volume_real_Ioo_of_le (by linarith : c-δ ≤ c+δ),
    show c+δ-(c-δ) = 2*δ by ring]
  calc
    C / δ * (ε / (4*C)) * (2*δ) = ε/2 := by field_simp; ring
    _ < ε := half_lt_self hε

end Profile

/-- If the weak equation holds after removing an arbitrary neighborhood
of the interface, the common time trace removes the interface entirely. -/
theorem remove_interface (hac : a < c) (hcb : c < b) (hA : IntegrableOn A (Ioo a b))
    (hB : ContinuousOn B (Icc a b))
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → χ =ᶠ[𝓝 c] 0 →
      (∫ t in Ioo a b, χ t * A t) = ∫ t in Ioo a b, deriv χ t * B t) :
    (∫ t in Ioo a b, A t) = 0 := by
  obtain ⟨p⟩ := profile_exists
  have hl := p.integral_limit hA c
  have hr := p.derivative_limit hac hcb hB
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall fun δ =>
    h _ (p.mask_smooth c δ) (p.mask_center c δ))) hr

end NavierStokes.Pressure
