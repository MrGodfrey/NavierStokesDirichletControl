module

public import NavierStokes.Potential.RungeField
public import NavierStokes.Spaces.InwardFlow

/-!
# Gauss formula for smooth functions on the closed fluid region

The boundary values and first derivatives are taken from the fluid side.
An inward shift followed by a cutoff gives ambient smooth test functions.
The one-sided derivatives converge under the integral by compactness.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ}

theorem integral_right_limit {K : Set (Point d)} {μ : Measure (Point d)} [IsFiniteMeasure μ]
    (hc : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) {r : ℝ} (hr : 0 < r)
    (g : ℝ → Point d → ℝ)
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 r ×ˢ K)) :
    Tendsto (fun t => ∫ x, g t x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, g 0 x ∂μ)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hg
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C) _ _ (integrable_const C)
  · filter_upwards [hm] with x hx
    apply (hg (0,x) ⟨⟨le_rfl,hr.le⟩,hx⟩).tendsto.comp
      (f := fun t => (t,x))
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,?_⟩
    filter_upwards [Icc_mem_nhdsGT hr] with t ht
    exact ⟨ht,hx⟩
  · filter_upwards [Icc_mem_nhdsGT hr] with t ht
    exact (integrable_on_support hc hm (w := g t)
      (hg.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht,hx⟩))).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhdsGT hr] with t ht
    exact hm.mono fun x hx => hC (t,x) ⟨ht,hx⟩

variable [NeZero d] (D : Domain d) {f : Point d → ℝ}

theorem Gauss.direction_closure (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) (v : Point d) :
    (∫ x, f x * ⟪D.normal x,v⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ∫ x, fderivWithin ℝ f (closure D.carrier) x v ∂D.bulk := by
  obtain ⟨F⟩ := D.inwardFlow_exists
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp F.eventually_mapsTo
  have hm : MapsTo (fun p : ℝ × Point d => F.phi p.1 p.2)
      (Icc 0 r ×ˢ closure D.carrier) (closure D.carrier) := by
    rintro ⟨t,x⟩ ⟨⟨ht,hu⟩,hx⟩
    rcases ht.eq_or_lt with he|he
    · change 0 = t at he
      simpa [← he] using hx
    exact subset_closure (h ⟨he,hu⟩ hx)
  have hB : ∀ᵐ x ∂D.bulk, x ∈ closure D.carrier :=
    (ae_restrict_mem D.isOpen.measurableSet).mono fun _ hx => subset_closure hx
  let w := fun t x => f (F.phi t x) * ⟪D.normal x,v⟫
  let b := fun t x => fderivWithin ℝ f (closure D.carrier) (F.phi t x)
      (v + t • fderiv ℝ F.W x v)
  have hw := integral_right_limit D.compact_boundary D.ae_boundary (show 0 < r from hr) w
    ((hf.continuousOn.comp F.phi_continuous.continuousOn
      (hm.mono_left (prod_mono_right frontier_subset_closure))).mul
      ((D.normal_continuousOn.comp (s := Icc (0:ℝ) r ×ˢ frontier D.carrier) continuous_snd.continuousOn
        (fun _ hx => hx.2)).inner (𝕜 := ℝ) continuousOn_const))
  have hb := integral_right_limit D.compact_closure hB (show 0 < r from hr) b
    (((hf.fderivWithin D.uniqueDiffOn_closure (m := ∞) (by simp)).continuousOn.comp
      F.phi_continuous.continuousOn hm).clm_apply
        (continuous_const.add (continuous_fst.smul
          (((F.smooth.continuous_fderiv (by simp)).comp continuous_snd).clm_apply
            continuous_const))).continuousOn)
  simp only [w,b,F.phi_zero,zero_smul,add_zero] at hw hb
  apply tendsto_nhds_unique hw
  refine (tendsto_const_nhds.mul hb).congr' ?_
  filter_upwards [F.eventually_mapsTo] with t ht
  obtain ⟨χ,V,hχ,_,hs,_,ho,hV,h1⟩ := smooth_plateau D.compact_closure
    (D.isOpen.preimage (F.phi_smooth t).continuous) ht
  let a := χ * (f ∘ F.phi t)
  have ha : ContDiff ℝ ∞ a := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.mul (((hf.mono subset_closure).contDiffAt
        (D.isOpen.mem_nhds (hs hx))).comp x (F.phi_smooth t).contDiffAt)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [a,hy]
  have he (x) (hx : x ∈ closure D.carrier) : a =ᶠ[𝓝 x] f ∘ F.phi t := by
    filter_upwards [ho.mem_nhds (hV hx)] with y hy
    simp [a,h1 y hy]
  refine Eq.trans ?_ ((Gauss.integral_direction D ha v).symm.trans ?_)
  · congr 1
    apply integral_congr_ae
    filter_upwards [hB] with x hx
    have hn := D.isOpen.mem_nhds (ht hx)
    rw [(he x hx).fderiv_eq, fderiv_comp x
      (((hf.mono subset_closure).contDiffAt hn).differentiableAt (by simp))
      ((F.phi_smooth t).differentiable (by simp) x), F.phi_fderiv,
      fderivWithin_of_mem_nhds (mem_of_superset hn subset_closure)]
    rfl
  · apply integral_congr_ae
    filter_upwards [D.ae_boundary] with x hx
    rw [(he x (frontier_subset_closure hx)).eq_of_nhds]
    rfl

end NavierStokes.Domain
