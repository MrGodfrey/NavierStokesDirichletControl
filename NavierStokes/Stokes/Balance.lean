module

public import NavierStokes.Stokes.Stage
public import NavierStokes.Energy.PhysicalEstimate
public import NavierStokes.Energy.WeakEnergy
import Mathlib.Tactic.Linarith

/-!
# Maximal estimates for the spectral heat problem

Testing by the time derivative gives a form-norm identity with the
squared mass norms of the time derivative and elliptic part. Applied
to a difference, the identity is uniform in both projection levels.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Stokes

open Energy Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {a b t : ℝ} {x : V} {f : ℝ → H} {w : ℝ → V} {d : ℝ → H}

omit [InnerProductSpace ℝ H] in
theorem sq_interval (hf : MemLp f 2 (timeMeasure a b)) (hab : a ≤ b) :
    IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume a b := by
  rw [timeMeasure,Measure.restrict_congr_set Ioo_ae_eq_Icc] at hf
  exact interval_norm_sq hab hf

omit [InnerProductSpace ℝ H] in
theorem norm_sq_interval (hf : MemLp f 2 (timeMeasure a b)) (hab : a ≤ b) :
    ‖hf.toLp f‖ ^ 2 = ∫ r in a..b, ‖f r‖ ^ 2 := by
  rw [Lp.norm_toLp]
  change lpNorm f 2 (timeMeasure a b) ^ 2 = _
  rw [timeMeasure,Measure.restrict_congr_set Ioo_ae_eq_Icc] at hf ⊢
  exact lpNorm_two_sq hab hf

namespace Approximation

theorem energy_derivative (h : Approximation i a b x f w d) :
    ∀ᵐ r ∂timeMeasure a b, deriv (fun s => ‖w s‖ ^ 2) r =
      ‖f r‖ ^ 2 - ‖d r‖ ^ 2 - ‖(d-f) r‖ ^ 2 := by
  filter_upwards [h.derivative,h.equation] with r hr he
  have hz := he (deriv w r)
  rw [hr.2,real_inner_self_eq_norm_sq,real_inner_comm (w r)] at hz
  rw [hr.1.norm_sq.deriv,Pi.sub_apply,norm_sub_sq_real]
  linarith only [hz]

theorem energy (h : Approximation i a b x f w d) (hf : MemLp f 2 (timeMeasure a b))
    (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + (∫ r in a..t, ‖d r‖ ^ 2) + (∫ r in a..t, ‖(d-f) r‖ ^ 2) =
      ‖x‖ ^ 2 + (∫ r in a..t, ‖f r‖ ^ 2) := by
  have hb := ht.1.trans ht.2
  have hsub := uIcc_subset_Icc (left_mem_Icc.mpr hb) ht
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
    (h.ac.mono (hsub.trans Icc_subset_uIcc))
  have he : AbsolutelyContinuousOnInterval (fun s => ‖w s‖ ^ 2) a t := by
    simpa only [sq,Function.comp_def,Pi.mul_def] using hn.mul hn
  have hd := ae_mono (timeMeasure_Ioc_le le_rfl ht.2) h.energy_derivative
  have hder : ∀ᵐ r, r ∈ uIoc a t → deriv (fun s => ‖w s‖ ^ 2) r =
      ‖f r‖ ^ 2 - ‖d r‖ ^ 2 - ‖(d-f) r‖ ^ 2 := by
    rw [uIoc_of_le ht.1]
    exact (ae_restrict_iff' measurableSet_Ioc).mp hd
  have hfi := (sq_interval hf hb).mono_set (hsub.trans Icc_subset_uIcc)
  have hdi := (sq_interval h.rate hb).mono_set (hsub.trans Icc_subset_uIcc)
  have hri := (sq_interval (h.rate.sub hf) hb).mono_set (hsub.trans Icc_subset_uIcc)
  have e := he.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hder,
    intervalIntegral.integral_sub (hfi.sub hdi) hri,
    intervalIntegral.integral_sub hfi hdi,h.initial] at e
  linarith only [e]

theorem maximal (h : Approximation i a b x f w d) (hf : MemLp f 2 (timeMeasure a b))
    (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + (∫ r in a..t, ‖d r‖ ^ 2) ≤ ‖x‖ ^ 2 + ‖hf.toLp f‖ ^ 2 := by
  have hb := ht.1.trans ht.2
  refine (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1
    (fun r _ => sq_nonneg ‖(d-f) r‖))).trans ((h.energy hf ht).le.trans ?_)
  rw [norm_sq_interval hf hb]
  exact add_le_add_right (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_of_all _ fun _ => sq_nonneg _) (sq_interval hf hb)) _

theorem form_bound (h : Approximation i a b x f w d) (hf : MemLp f 2 (timeMeasure a b))
    (ht : t ∈ Icc a b) : ‖w t‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖hf.toLp f‖ ^ 2 :=
  (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1
    (fun r _ => sq_nonneg ‖d r‖))).trans (h.maximal hf ht)

theorem derivative_bound (h : Approximation i a b x f w d)
    (hf : MemLp f 2 (timeMeasure a b)) (hab : a ≤ b) :
    ‖h.rate.toLp d‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖hf.toLp f‖ ^ 2 := by
  rw [norm_sq_interval h.rate hab]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (h.maximal hf (right_mem_Icc.mpr hab))

end Approximation
end NavierStokes.Stokes
