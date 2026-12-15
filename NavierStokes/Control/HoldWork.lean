module

public import NavierStokes.Spaces.Variation
public import NavierStokes.Equations.Tracking
public import NavierStokes.Control.GoodTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The work of a fixed stationary residual in the trace switch

Test functions take values in the H¹ graph of the solenoidal zero-trace
space. The small dual error is absorbed into integrated dissipation.
The size of the regular part appears only multiplied by holding time and
a bound on the L² norm. All estimates apply to every prefix, including
those ending before the holding interval.
-/

@[expose] public section

open Set MeasureTheory

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {F : D.VDual} {f : D.Velocity}
  {ξ h s t M : ℝ} {z : ℝ → D.VGraph}

/-- An estimate wherever the kinetic energy is bounded by M. -/
theorem hold_pointwise (hf : ‖F - D.load f‖ ≤ ξ) (v : D.VGraph)
    (hv : ‖D.VEmbed v‖ ^ 2 ≤ M) :
    4 * |F v| ≤ ‖v‖ ^ 2 + (4 * ξ ^ 2 + 4 * ‖f‖ * Real.sqrt M) := by
  have hb : ‖D.VEmbed v‖ ≤ Real.sqrt M := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hv
  linarith only [D.load_estimate hf v, sq_nonneg (2 * ξ - ‖v‖),
    mul_le_mul_of_nonneg_left hb (norm_nonneg f)]

theorem hold_integral (hf : ‖F - D.load f‖ ≤ ξ)
    (hh : 0 ≤ h) (hs : 0 ≤ s) (ht : t ≤ h+s)
    (hz : MemLp z 2 (timeMeasure 0 (h+s)))
    (hM : ∀ᵐ r ∂timeMeasure 0 (h+s), ‖D.VEmbed (z r)‖ ^ 2 ≤ M) :
    4 * (∫ r in Ioc h t, |F (z r)|) ≤
      (∫ r in Ioc 0 t, ‖z r‖ ^ 2) + s * (4 * ξ ^ 2 + 4 * ‖f‖ * Real.sqrt M) := by
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  let C := 4 * ξ ^ 2 + 4 * ‖f‖ * Real.sqrt M
  have hc : 0 ≤ C := by unfold C; positivity
  have hm := timeMeasure_mono hh ht
  have hw : Integrable (fun r => |F (z r)|) (timeMeasure h t) :=
    (F.integrable_comp ((hz.mono_measure hm).integrable (by norm_num))).abs
  have hid : IntegrableOn (fun r => ‖z r‖ ^ 2) (Ioo 0 t) :=
    (hz.norm.integrable_sq).mono_measure (timeMeasure_mono le_rfl ht)
  have sub : Ioo h t ⊆ Ioo 0 t := Ioo_subset_Ioo hh le_rfl
  have hd := hid.mono_set sub
  have hk : IntegrableOn (fun _ : ℝ => C) (Ioo h t) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hle : (fun r => 4 * |F (z r)|) ≤ᵐ[timeMeasure h t] fun r => ‖z r‖ ^ 2 + C :=
    ae_mono hm (hM.mono fun r hr => hold_pointwise hf _ hr)
  have hi := setIntegral_mono_ae_restrict (hw.const_mul 4) (hd.add hk) hle
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hd hk, setIntegral_const, smul_eq_mul] at hi
  refine hi.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hc))
  · exact setIntegral_mono_set hid (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hx => sub hx)
  · rw [Real.volume_real_Ioo]
    exact max_le (by linarith) hs

/-- A bound prior to the dual decomposition. The only term from the
fixed load F is its actual action on the correction. -/
def RawEnergy (F : D.VDual) (h s A B p : ℝ) (z : ℝ → D.VGraph) (E : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, IsLUB (E '' Icc 0 (h+s)) M ∧
    (∀ᵐ r ∂timeMeasure 0 (h+s), ‖D.VEmbed (z r)‖^2 = E r) ∧
    ∀ t ∈ Icc 0 (h+s), 0 ≤ E t ∧
      E t + (3/2) * (∫ r in Ioc 0 t, ‖z r‖^2) ≤ A * M + B + 2 * p * Real.sqrt M +
        2 * (∫ r in Ioc h t, |F (z r)|)

theorem RawEnergy.prefix {A C K p : ℝ} {E : ℝ → ℝ}
    (he : RawEnergy F h s A (C * (h * (K + K^2)^2)) p z E)
    (hh : 0 ≤ h) (hs : 0 ≤ s) (hC : 2 ≤ C)
    (hz : MemLp z 2 (timeMeasure 0 (h+s))) (hf : ‖F - D.load f‖ ≤ ξ) :
    Control.PrefixEnergy (h+s) A (C * (h * (K + K^2)^2 + s * ξ^2)) (p + s * ‖f‖)
      E (fun t => ∫ r in Ioc 0 t, ‖z r‖^2) := by
  obtain ⟨M,hM,hae,he⟩ := he
  have hbound : ∀ᵐ r ∂timeMeasure 0 (h+s), ‖D.VEmbed (z r)‖^2 ≤ M := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with r hr hr'
    exact hr.le.trans (hM.1 (mem_image_of_mem E (mem_Icc_of_Ioo hr')))
  refine ⟨M,hM,fun t ht => ⟨(he t ht).1,integral_nonneg fun _ => sq_nonneg _,?_⟩⟩
  have hw := hold_integral hf hh hs ht.2 hz hbound
  have hc := mul_le_mul_of_nonneg_right hC (show 0 ≤ s * ξ^2 by positivity)
  linarith only [(he t ht).2, hw, hc]

end NavierStokes.Domain
