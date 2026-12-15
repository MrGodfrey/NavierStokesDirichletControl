module

public import NavierStokes.Spaces.Partition
public import NavierStokes.Energy.AlmostEverywhere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Removing a single time slice in a weak evolution equation

A smooth mask equals zero near the junction and one outside a shrinking
interval. Its derivative need not be small in L¹. Its signed integral
vanishes, so subtracting the common weak trace suffices.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace NavierStokes.Pressure

noncomputable section

structure Profile where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  supp : tsupport f ⊆ Ioo (-1) 1
  bounds : ∀ x, f x ∈ Icc 0 1
  center : ∀ᶠ x in 𝓝 0, f x = 1

theorem profile_exists : Nonempty Profile := by
  obtain ⟨f,V,hd,hc,hs,hb,ho,hv,hf⟩ :=
    smooth_plateau (isCompact_singleton (x := (0 : ℝ))) isOpen_Ioo
      (singleton_subset_iff.mpr (show (0 : ℝ) ∈ Ioo (-1) 1 from ⟨neg_one_lt_zero,zero_lt_one⟩))
  exact ⟨⟨f,hd,hc,hs,hb,Filter.eventually_of_mem (ho.mem_nhds (hv rfl)) hf⟩⟩

namespace Profile

variable (p : Profile) {a b c δ t : ℝ}

def mask (c δ t : ℝ) := 1 - p.f ((t-c)/δ)

theorem mask_smooth (c δ : ℝ) : ContDiff ℝ ∞ (p.mask c δ) :=
  contDiff_const.sub (p.smooth.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem mask_center (c δ : ℝ) : p.mask c δ =ᶠ[𝓝 c] 0 := by
  have hc : Tendsto (fun t : ℝ => (t-c)/δ) (𝓝 c) (𝓝 0) := by
    simpa only [Pi.sub_apply, id_eq, sub_self, zero_div] using
      (((continuous_id.sub continuous_const).div_const δ : Continuous (fun t : ℝ => (t-c)/δ)).tendsto c)
  filter_upwards [hc.eventually p.center] with x hx
  exact sub_eq_zero.mpr hx.symm

theorem mask_bounds (c δ t : ℝ) : ‖p.mask c δ t‖ ≤ 1 := by
  have hb := p.bounds ((t-c)/δ)
  rw [mask, Real.norm_of_nonneg (sub_nonneg.mpr hb.2)]
  exact sub_le_self _ hb.1

theorem outside (hδ : 0 < δ) (ht : t ∉ Ioo (c-δ) (c+δ)) : (t-c)/δ ∉ tsupport p.f := by
  intro hx
  obtain ⟨hl,hr⟩ := p.supp hx
  rw [lt_div_iff₀ hδ] at hl
  rw [div_lt_iff₀ hδ] at hr
  exact ht ⟨by linarith,by linarith⟩

theorem mask_off (hδ : 0 < δ) (ht : t ∉ Ioo (c-δ) (c+δ)) : p.mask c δ t = 1 := by
  rw [mask,image_eq_zero_of_notMem_tsupport (p.outside hδ ht),sub_zero]

theorem deriv_mask (c δ t : ℝ) :
    deriv (p.mask c δ) t = -(deriv p.f ((t-c)/δ) * (1/δ)) := by
  have h₁ := ((hasDerivAt_id' t).sub_const c).div_const δ
  have h₂ := ((p.smooth.differentiable (by simp) _).hasDerivAt.comp t h₁).const_sub 1
  exact h₂.deriv

theorem deriv_off (hδ : 0 < δ) (ht : t ∉ Ioo (c-δ) (c+δ)) : deriv (p.mask c δ) t = 0 := by
  have hn : (t-c)/δ ∉ tsupport (deriv p.f) := fun hx =>
    p.outside hδ ht (tsupport_deriv_subset hx)
  rw [deriv_mask,image_eq_zero_of_notMem_tsupport hn,zero_mul,neg_zero]

theorem deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (c δ t : ℝ), 0 < δ → ‖deriv (p.mask c δ) t‖ ≤ C / δ := by
  obtain ⟨C,hC⟩ := p.compact.deriv.exists_bound_of_continuous
    (p.smooth.continuous_deriv (by simp))
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun c δ t hδ => ?_⟩
  rw [deriv_mask,norm_neg,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/δ),
    ← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right ((hC _).trans (le_max_left _ _)) hδ.le

theorem deriv_total (hac : a < c) (hcb : c < b) (hδ : 0 < δ)
    (hl : δ < c-a) (hr : δ < b-c) : (∫ t in Ioo a b, deriv (p.mask c δ) t) = 0 := by
  have hs := p.mask_smooth c δ
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hac.trans hcb).le,
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hs.differentiable (by simp) x)
      ((hs.continuous_deriv (by simp)).intervalIntegrable _ _),
    p.mask_off hδ (fun h => by linarith only [h.2,hr]),
    p.mask_off hδ (fun h => by linarith only [h.1,hl]),sub_self]

theorem integral_limit {A : ℝ → ℝ} (hA : IntegrableOn A (Ioo a b)) (c : ℝ) :
    Tendsto (fun δ => ∫ t in Ioo a b, p.mask c δ t * A t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioo a b, A t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖A t‖)
    (.of_forall fun δ => (p.mask_smooth c δ).continuous.aestronglyMeasurable.mul
      hA.aestronglyMeasurable) (.of_forall fun δ => ae_of_all _ fun t => ?_) hA.norm ?_
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.mask_bounds _ _ _)
  · filter_upwards [(countable_singleton c).ae_notMem (volume.restrict (Ioo a b))]
      with t ht
    have hn : t ≠ c := ht
    have hd := abs_pos.mpr (sub_ne_zero.mpr hn)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hd)] with δ hδ he
    have hout : t ∉ Ioo (c-δ) (c+δ) := by
      intro hi
      exact he.not_ge (abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩)
    rw [p.mask_off hδ hout,one_mul]

end Profile
end
end NavierStokes.Pressure
