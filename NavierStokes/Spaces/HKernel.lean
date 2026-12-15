module

public import NavierStokes.Pressure.Parametric
public import NavierStokes.Spaces.ZeroExtend
public import NavierStokes.Spaces.Partition
import Mathlib.Tactic.NormNum

/-!
# Smoothing the pushforward of a solenoidal field

The source is only L². We absorb its signed weights into finite measures
and differentiate a smooth kernel with a compact parameter domain.
The divergence identity uses the ambient gradients in the definition of H.
-/

@[expose] public section

open NavierStokes.Pressure MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

/-- Integrable nonnegative weights can be put into the parameter measure. -/
private theorem smooth_pos {w : Point d → ℝ} (hw : Integrable w D.bulk) (hn : ∀ x, 0 ≤ w x)
    {k : Point d → Point d → ℝ} (hk : ContDiff ℝ ∞ k.uncurry) :
    ContDiff ℝ ∞ (fun y => ∫ x, w x * k y x ∂D.bulk) ∧
    ∀ y e, fderiv ℝ (fun y => ∫ x, w x * k y x ∂D.bulk) y e =
      ∫ x, w x * fderiv ℝ (fun z => k z x) y e ∂D.bulk := by
  let μ := D.bulk.withDensity (fun x => ENNReal.ofReal (w x))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hw.2
  have hm : ∀ᵐ x ∂μ, x ∈ closure D.carrier := by
    refine Filter.Eventually.filter_mono (withDensity_absolutelyContinuous D.bulk _).ae_le ?_
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx using subset_closure hx
  have he (g : Point d → ℝ) :
      (∫ x in closure D.carrier, g x ∂μ) = ∫ x, w x * g x ∂D.bulk := by
    rw [Measure.restrict_eq_self_of_ae_mem hm]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) g]
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  have hfun : (fun y => ∫ x, w x * k y x ∂D.bulk) =
      (fun y => ∫ x in closure D.carrier, k y x ∂μ) := funext fun y => (he (k y)).symm
  rw [hfun]
  exact ⟨ContDiff.parametric_integral (f := k) D.compact_closure (Set.Subset.refl _)
    (measure_ne_top μ _) hk, fun y e => (param_deriv_apply D.compact_closure hk y e).trans (he _)⟩

private theorem int_mul_cont {w : Point d → ℝ} (hw : Integrable w D.bulk)
    {g : Point d → ℝ} (hg : Continuous g) :
    Integrable (fun x => w x * g x) D.bulk := by
  obtain ⟨M,hM⟩ := D.compact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact hw.mul_bdd hg.aestronglyMeasurable
    ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => hM x (subset_closure hx))

private theorem smooth_weight {w : Point d → ℝ} (hw : Integrable w D.bulk)
    {k : Point d → Point d → ℝ} (hk : ContDiff ℝ ∞ k.uncurry) :
    ContDiff ℝ ∞ (fun y => ∫ x, w x * k y x ∂D.bulk) ∧
    ∀ y e, fderiv ℝ (fun y => ∫ x, w x * k y x ∂D.bulk) y e =
      ∫ x, w x * fderiv ℝ (fun z => k z x) y e ∂D.bulk := by
  let v := fun x => |w x|
  have h₁ := smooth_pos (hw.add hw.abs) (fun x => neg_le_iff_add_nonneg'.mp (neg_le_abs (w x))) hk
  have h₂ := smooth_pos hw.abs (fun x => abs_nonneg _) hk
  have he (g : Point d → ℝ) (hc : Continuous g) :
      (∫ x, w x * g x ∂D.bulk) =
      (∫ x, (w+v) x * g x ∂D.bulk) - ∫ x, v x * g x ∂D.bulk := by
    simp only [Pi.add_apply,add_mul]
    rw [integral_add (int_mul_cont hw hc) (int_mul_cont hw.abs hc),add_sub_cancel_right]
  have hf : (fun y => ∫ x, w x * k y x ∂D.bulk) =
      (fun y => ∫ x, (w+v) x * k y x ∂D.bulk) - (fun y => ∫ x, v x * k y x ∂D.bulk) :=
    funext fun y => he (k y) (hk.continuous.comp (continuous_const.prodMk continuous_id))
  rw [hf]
  refine ⟨h₁.1.sub h₂.1, fun y e => ?_⟩
  rw [fderiv_sub (h₁.1.differentiable (by simp) y) (h₂.1.differentiable (by simp) y),
    sub_apply, h₁.2, h₂.2]
  apply (he _ _).symm
  exact ((param_deriv_smooth hk).continuous.comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

private theorem push_kernel {ρ : Point d → ℝ} {Φ : Point d → Point d}
    (hρ : ContDiff ℝ ∞ ρ) (hΦ : ContDiff ℝ ∞ Φ) (x y v : Point d) :
    fderiv ℝ (fun w => ρ (y - Φ w)) x v =
      - ∑ i, (fderiv ℝ Φ x v) i * fderiv ℝ (fun z => ρ (z - Φ x)) y (axis i) := by
  have dρ := (hρ.differentiable (by simp) (y - Φ x)).hasFDerivAt
  have dx := dρ.comp x (((hΦ.differentiable (by simp) x).hasFDerivAt).const_sub y)
  have dy := dρ.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const (Φ x))
  simp only [Function.comp_def, id] at dx dy
  rw [dx.fderiv, dy.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, neg_inj]
  conv_lhs => rw [← Domain.sum_axis (fderiv ℝ Φ x v), map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Ambient testing does not require a support hypothesis on bounded domains. -/
theorem H_ambient_fderiv {u : D.Velocity} (hu : u ∈ D.H) {ψ : Point d → ℝ}
    (hs : ContDiff ℝ ∞ ψ) :
    Integrable (fun x => fderiv ℝ ψ x (u x)) D.bulk ∧
      (∫ x, fderiv ℝ ψ x (u x) ∂D.bulk) = 0 := by
  obtain ⟨χ,V,dc,hc,_,_,hV,hK,hχ⟩ :=
    smooth_plateau D.compact_closure isOpen_univ (Set.subset_univ _)
  let φ := χ * ψ
  have hd : ContDiff ℝ ∞ φ := dc.mul hs
  have hcs : HasCompactSupport φ := hc.mul_right
  have hg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp
      (hd.continuous_fderiv (by simp))
  have hgc : HasCompactSupport (gradient φ) :=
    (hcs.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ (Point d)).symm)
  have hm : MemLp (gradient φ) 2 D.bulk := hg.memLp_of_hasCompactSupport hgc
  let g := hm.toLp _
  have hg' : g ∈ D.testGradients Set.univ := ⟨φ,hd,hcs,Set.subset_univ _,hm.coeFn_toLp⟩
  have he : (fun x => ⟪g x,u x⟫) =ᵐ[D.bulk] (fun x => fderiv ℝ ψ x (u x)) := by
    filter_upwards [hm.coeFn_toLp,ae_restrict_mem D.isOpen.measurableSet] with x hx hxd
    have hl : φ =ᶠ[nhds x] ψ := by
      filter_upwards [hV.mem_nhds (hK (subset_closure hxd))] with y hy
      simp [φ,hχ y hy]
    change ⟪hm.toLp _ x,u x⟫ = _
    rw [hx, ← InnerProductSpace.toDual_apply_apply, toDual_gradient, hl.fderiv_eq]
  have hz := (Submodule.mem_orthogonal _ _).mp hu g (Submodule.subset_span hg')
  rw [L2.inner_def] at hz
  exact ⟨(L2.integrable_inner g u).congr he, (integral_congr_ae he).symm.trans hz⟩

private theorem kernel_cancel {u : D.Velocity} (hu : u ∈ D.H)
    {ρ : Point d → ℝ} {Φ : Point d → Point d}
    (hρ : ContDiff ℝ ∞ ρ) (hΦ : ContDiff ℝ ∞ Φ) (y : Point d) :
    (∫ x, ∑ i, (fderiv ℝ Φ x (u x)) i *
       fderiv ℝ (fun z => ρ (z - Φ x)) y (axis i) ∂D.bulk) = 0 := by
  have hψ : ContDiff ℝ ∞ (fun x => ρ (y - Φ x)) := hρ.comp (contDiff_const.sub hΦ)
  have hz := (H_ambient_fderiv hu hψ).2
  simp only [push_kernel hρ hΦ, integral_neg, neg_eq_zero] at hz
  exact hz

variable (D)

/-- Smooth the vector-valued pushforward measure; no inverse or determinant is needed. -/
def smoothPush (u : D.Velocity) (Φ : Point d → Point d) (ρ : Point d → ℝ) (y : Point d) :
    Point d := ∫ x, ρ (y - Φ x) • fderiv ℝ Φ x (u x) ∂D.bulk

variable (u : D.Velocity) {Φ : Point d → Point d} (hΦ : ContDiff ℝ ∞ Φ)
    {ρ : Point d → ℝ} (hρ : ContDiff ℝ ∞ ρ)

include hΦ in
theorem pushVelocity_memLp :
    MemLp (fun x => fderiv ℝ Φ x (u x)) 2 D.bulk := by
  have hd := hΦ.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := D.compact_closure.exists_bound_of_continuousOn hd.continuousOn
  have hc : Continuous (fun z : (Point d →L[ℝ] Point d) × Point d => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (Lp.memLp u).of_le_mul (c := M) (hc.comp_aestronglyMeasurable
    (hd.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable _))) ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact ((fderiv ℝ Φ x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hM x (subset_closure hx)) (norm_nonneg _))

def pushVelocity : D.Velocity := (D.pushVelocity_memLp u hΦ).toLp _

theorem pushVelocity_ae : ⇑(D.pushVelocity u hΦ) =ᵐ[D.bulk] (fun x => fderiv ℝ Φ x (u x)) :=
  (D.pushVelocity_memLp u hΦ).coeFn_toLp

theorem smoothPush_eq {v : D.Velocity}
    (hv : ⇑v =ᵐ[D.bulk] (fun x => fderiv ℝ Φ x (u x))) (ρ : Point d → ℝ) (y : Point d) :
    D.smoothPush u Φ ρ y = ∫ x, ρ (y - Φ x) • v x ∂D.bulk := by
  exact integral_congr_ae (hv.symm.mono fun x hx => congrArg (ρ (y - Φ x) • ·) hx)

private theorem bulk_fin : IsFiniteMeasure D.bulk :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt D.compact_closure.measure_lt_top).ne

include hΦ in
theorem pushVelocity_integrable (i : Fin d) :
    Integrable (fun x => fderiv ℝ Φ x (u x) i) D.bulk := by
  have := bulk_fin D
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
    ((D.pushVelocity_memLp u hΦ).integrable (by norm_num))

include hΦ hρ

theorem smoothPush_integrable (y : Point d) :
    Integrable (fun x => ρ (y - Φ x) • fderiv ℝ Φ x (u x)) D.bulk := by
  have := bulk_fin D
  have hc : Continuous (fun x => ρ (y - Φ x)) := hρ.continuous.comp (continuous_const.sub hΦ.continuous)
  obtain ⟨M,hM⟩ := D.compact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact ((D.pushVelocity_memLp u hΦ).integrable (by norm_num)).bdd_smul M
    hc.aestronglyMeasurable ((ae_restrict_mem D.isOpen.measurableSet).mono
      fun x hx => hM x (subset_closure hx))

theorem smoothPush_component (y : Point d) (i : Fin d) :
    D.smoothPush u Φ ρ y i = ∫ x, (fderiv ℝ Φ x (u x)) i * ρ (y - Φ x) ∂D.bulk := by
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (D.smoothPush u Φ ρ y) = _
  rw [smoothPush, ← ContinuousLinearMap.integral_comp_comm _ (D.smoothPush_integrable u hΦ hρ y)]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [map_smul, smul_eq_mul, mul_comm]; rfl)

omit hΦ hρ in
private theorem smoothPush_kernel (hΦ : ContDiff ℝ ∞ Φ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (Function.uncurry fun y x => ρ (y - Φ x)) :=
  hρ.comp (contDiff_fst.sub (hΦ.comp contDiff_snd))

theorem smoothPush_contDiff : ContDiff ℝ ∞ (D.smoothPush u Φ ρ) := by
  rw [contDiff_euclidean]
  intro i
  simp only [D.smoothPush_component u hΦ hρ]
  exact (smooth_weight (D.pushVelocity_integrable u hΦ i) (smoothPush_kernel hΦ hρ)).1

theorem smoothPush_fderiv (y e : Point d) (i : Fin d) :
    fderiv ℝ (fun z => D.smoothPush u Φ ρ z i) y e =
      ∫ x, (fderiv ℝ Φ x (u x)) i * fderiv ℝ (fun z => ρ (z - Φ x)) y e ∂D.bulk := by
  simp only [D.smoothPush_component u hΦ hρ]
  exact (smooth_weight (D.pushVelocity_integrable u hΦ i) (smoothPush_kernel hΦ hρ)).2 y e

/-- Pointwise divergence cancellation, using the differential of the deformation. -/
theorem smoothPush_div (hu : u ∈ D.H) (y : Point d) :
    (∑ i, fderiv ℝ (fun z => D.smoothPush u Φ ρ z i) y (axis i)) = 0 := by
  simp only [D.smoothPush_fderiv u hΦ hρ]
  have hi (i : Fin d) (_ : i ∈ Finset.univ) : Integrable (fun x =>
      (fderiv ℝ Φ x (u x)) i * fderiv ℝ (fun z => ρ (z - Φ x)) y (axis i)) D.bulk :=
    int_mul_cont (D.pushVelocity_integrable u hΦ i)
      (((param_deriv_smooth (smoothPush_kernel hΦ hρ)).continuous.comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
  rw [← integral_finsetSum Finset.univ hi]
  exact kernel_cancel hu hρ hΦ y

omit hρ
open scoped Pointwise

theorem smoothPush_support (hc : HasCompactSupport ρ) :
    tsupport (D.smoothPush u Φ ρ) ⊆ Φ '' closure D.carrier + tsupport ρ := by
  refine closure_minimal ?_
    (((D.compact_closure.image hΦ.continuous).add hc.isCompact).isClosed)
  intro y hy
  by_contra hz
  apply hy
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  have hzero : y - Φ x ∉ tsupport ρ := fun h =>
    hz (Set.mem_add.mpr ⟨Φ x,Set.mem_image_of_mem _ (subset_closure hx),y - Φ x,h,
      add_sub_cancel _ _⟩)
  simp only [image_eq_zero_of_notMem_tsupport hzero, zero_smul, Pi.zero_apply]

theorem smoothPush_compact (hc : HasCompactSupport ρ) :
    HasCompactSupport (D.smoothPush u Φ ρ) :=
  ((D.compact_closure.image hΦ.continuous).add hc.isCompact).of_isClosed_subset
    (isClosed_tsupport _) (D.smoothPush_support u hΦ hc)

end NavierStokes.Domain
