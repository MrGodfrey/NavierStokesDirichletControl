module

public import NavierStokes.Spaces.Mollify
public import NavierStokes.Spaces.TraceUnique
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Quantitative approximation by small kernels in L²

The estimate only uses the translation modulus of the L² class. In
particular the kernel may be centred away from the origin.
-/

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped ContDiff ENNReal Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_shift (u : Ambient d E) : Continuous fun z => shift z u := by
  let F : Point d → C(Point d,Point d) := fun z =>
    ⟨fun x => x+z,continuous_id.add continuous_const⟩
  have hc : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F
    (continuous_snd.add continuous_fst)
  exact (continuous_const (y := u)).compMeasurePreservingLp hc
    (fun z => measurePreserving_add_right volume z) ENNReal.ofNat_ne_top

theorem shift_sub_ae (u : Ambient d E) (z : Point d) :
    ⇑(shift (-z) u - u) =ᵐ[volume] (fun x => u (x-z) - u x) := by
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [shift_ae (-z) u] with x hx
  rw [Pi.sub_apply,hx,sub_eq_add_neg x]

namespace Kernel

variable (k : Kernel d) (u : Ambient d E)

def error (z x : Point d) : ℝ := k.weight z * ‖u (x-z) - u x‖^2

omit [NormedSpace ℝ E] in
theorem error_nonneg (z x : Point d) : 0 ≤ k.error u z x :=
  mul_nonneg (k.nonneg z) (sq_nonneg _)

theorem error_integrable (z : Point d) : Integrable (k.error u z) := by
  have hm := (Lp.memLp (shift (-z) u - u)).ae_eq (shift_sub_ae u z)
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).const_mul _

theorem error_integral (z : Point d) :
    (∫ x, k.error u z x) = k.weight z * ‖shift (-z) u - u‖^2 := by
  rw [l2_norm_sq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [shift_sub_ae u z] with x hx
  rw [error,hx]

theorem error_prod : Integrable (Function.uncurry (k.error u)) (volume.prod volume) := by
  have hs : StronglyMeasurable (Function.uncurry (k.error u)) :=
    (k.smooth.continuous.comp continuous_fst).stronglyMeasurable.mul
      ((((Lp.stronglyMeasurable u).comp_measurable (measurable_snd.sub measurable_fst)).sub
        ((Lp.stronglyMeasurable u).comp_measurable measurable_snd)).norm.pow 2)
  refine (integrable_prod_iff hs.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (k.error_integrable u),?_⟩
  simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (k.error_nonneg u _ _),
    k.error_integral]
  have hc : Continuous (fun z => ‖shift (-z) u - u‖^2) :=
    (((continuous_shift u).comp continuous_neg).sub (continuous_const (y := u))).norm.pow 2
  exact (k.smooth.continuous.mul hc).integrable_of_hasCompactSupport k.compact.mul_right

theorem integrable_weight : Integrable k.weight :=
  k.smooth.continuous.integrable_of_hasCompactSupport k.compact

theorem weighted_sq_le [CompleteSpace E] (v : Point d → E)
    (hv : Integrable fun z => k.weight z • v z)
    (hv' : Integrable fun z => k.weight z * ‖v z‖^2) :
    ‖∫ z, k.weight z • v z‖^2 ≤ ∫ z, k.weight z * ‖v z‖^2 := by
  let a := ‖∫ z, k.weight z • v z‖
  have ha : 0 ≤ a := norm_nonneg _
  have h := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm
    (fun z => k.weight z • v z) (μ := volume)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)
  change 2 * a * a ≤ _ at h
  rw [← integral_const_mul] at h
  have H : 2 * a * a ≤ ∫ z, k.weight z * ‖v z‖^2 + k.weight z * a^2 := by
    refine h.trans (integral_mono (hv.norm.const_mul _) (hv'.add (k.integrable_weight.mul_const _))
      fun z => ?_)
    rw [norm_smul,Real.norm_of_nonneg (k.nonneg z)]
    linarith only [mul_nonneg (k.nonneg z) (sq_nonneg (a-‖v z‖))]
  rw [integral_add hv' (k.integrable_weight.mul_const _), integral_mul_const, k.mass,one_mul] at H
  change a^2 ≤ _
  linarith only [H]

theorem pointwise_error [CompleteSpace E] (x : Point d)
    (hi : Integrable (fun z => k.error u z x)) :
    ‖k.mollify u x - u x‖^2 ≤ ∫ z, k.error u z x := by
  have h : Integrable (fun z => k.weight z • u (x-z)) :=
    k.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) k.smooth.continuous
      ((Lp.memLp u).locallyIntegrable (by simp)) x
  have h' := k.integrable_weight.smul_const (u x)
  have he : k.mollify u x - u x = ∫ z, k.weight z • (u (x-z) - u x) := by
    simp_rw [smul_sub]
    rw [integral_sub h h',integral_smul_const,k.mass,one_smul,k.mollify_apply]
  rw [he]
  apply k.weighted_sq_le (fun z => u (x-z) - u x) _ hi
  simp_rw [smul_sub]
  exact h.sub h'

theorem total_error {ε : ℝ}
    (h : ∀ z ∈ tsupport k.weight, ‖shift (-z) u - u‖ ≤ ε) :
    (∫ x, ∫ z, k.error u z x) ≤ ε^2 := by
  rw [← integral_integral_swap (k.error_prod u)]
  have hi := (k.error_prod u).integral_prod_left
  have h' : (∫ z, ∫ x, k.error u z x) ≤ ∫ z, k.weight z * ε^2 := by
    apply integral_mono hi (k.integrable_weight.mul_const _)
    intro z
    change (∫ x, k.error u z x) ≤ _
    rw [k.error_integral]
    by_cases hz : z ∈ tsupport k.weight
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h z hz) _) (k.nonneg z)
    · simp only [image_eq_zero_of_notMem_tsupport hz,zero_mul,le_refl]
  rwa [integral_mul_const,k.mass,one_mul] at h'

end Kernel

omit [NormedSpace ℝ E] in
theorem continuous_mem_bulk (D : Domain d) {f : Point d → E} (hf : Continuous f) :
    MemLp f 2 D.bulk := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact (((hf.norm.pow 2).continuousOn).integrableOn_compact D.compact_closure).mono_set
    subset_closure

namespace Kernel

variable {D : Domain d} (k : Kernel d)

def approx (u : D.Bulk E) : D.Bulk E :=
  (D.continuous_mem_bulk (k.mollify_smooth (D.zeroExtend u)).continuous).toLp _

theorem approx_ae (u : D.Bulk E) :
    ⇑(k.approx u) =ᵐ[D.bulk] k.mollify (D.zeroExtend u) :=
  MemLp.coeFn_toLp _

theorem approx_bound [CompleteSpace E] (u : D.Bulk E) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ z ∈ tsupport k.weight, ‖shift (-z) (D.zeroExtend u) - D.zeroExtend u‖ ≤ ε) :
    ‖k.approx u - u‖ ≤ ε := by
  let v := D.zeroExtend u
  let G := fun x => ∫ z, k.error v z x
  have hG : Integrable G := (k.error_prod v).integral_prod_right
  have hG' : ∀ x, 0 ≤ G x := fun x => integral_nonneg fun z => k.error_nonneg v z x
  have hi : Integrable (fun x => ‖(k.approx u - u) x‖^2) D.bulk :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [← sq_le_sq₀ (norm_nonneg _) he, l2_norm_sq]
  refine le_trans ?_ (k.total_error v h)
  refine le_trans ?_ (setIntegral_le_integral hG (ae_of_all _ hG') (s := D.carrier))
  apply integral_mono_ae hi hG.integrableOn
  filter_upwards [Lp.coeFn_sub (k.approx u) u, k.approx_ae u, ae_restrict_mem D.isOpen.measurableSet,
    ae_restrict_of_ae (D.zeroExtend_ae u),ae_restrict_of_ae (k.error_prod v).prod_left_ae]
    with x hx hx' hxD hv hI
  rw [hx,Pi.sub_apply,hx']
  rw [indicator_of_mem hxD] at hv
  rw [← hv]
  exact k.pointwise_error v x hI

theorem approx_tendsto [CompleteSpace E] {ι : Type*} {l : Filter ι}
    {K : ι → Kernel d} {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ i, tsupport (K i).weight ⊆ ball 0 (r i)) (u : D.Bulk E) :
    Tendsto (fun i => (K i).approx u) l (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    ((continuous_shift (D.zeroExtend u)).continuousAt (x := 0)) (ε/2) (half_pos hε)
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with i hi
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((K i).approx_bound u (half_pos hε).le ?_) (half_lt_self hε)
  intro z hz
  have h' : dist (-z) 0 < δ := by
    rw [dist_zero_right,norm_neg,← dist_zero_right]
    exact lt_trans (mem_ball.mp (h i hz)) hi
  have H := hc h'
  rw [shift_zero,dist_eq_norm] at H
  exact H.le

end Kernel

end NavierStokes.Domain
