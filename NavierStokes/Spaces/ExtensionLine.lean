module

public import NavierStokes.Spaces.ExtensionGrid
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Integration along inward half-lines

The zero indicator enters only after differentiating the smooth field.
On the portion of the ray outside the domain the smooth field must be
off its support, so the one-dimensional estimate controls the original
value using only derivatives in the fluid.
-/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped ContDiff ENNReal

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U : Set (Point d)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def frame (R : Point d ≃ₗᵢ[ℝ] Point d) : (Fin d → ℝ) ≃L[ℝ] Point d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.trans R.toContinuousLinearEquiv

theorem frame_volume (R : Point d ≃ₗᵢ[ℝ] Point d) : MeasurePreserving (frame R) :=
  R.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin d))

theorem frame_update (R : Point d ≃ₗᵢ[ℝ] Point d) (x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    frame R x - frame R (update x i t) = (x i - t) • R (axis i) := by
  rw [← map_sub, ← map_smul]
  change R (WithLp.toLp 2 (x - update x i t)) = _
  congr 1
  ext j
  by_cases h : j = i
  · subst j
    simp [axis]
  · simp [axis,h]

theorem frame_deriv (R : Point d ≃ₗᵢ[ℝ] Point d) (x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    deriv (frame R ∘ update x i) t = R (axis i) := by
  rw [fderiv_comp_deriv _ (frame R).differentiableAt (hasDerivAt_update x i t).differentiableAt,
    ContinuousLinearEquiv.fderiv,deriv_update]
  rfl

theorem grid_line (R : Point d ≃ₗᵢ[ℝ] Point d)
    (hR : ∀ y ∈ D.carrier ∩ U, ∀ z ∈ U, ∀ (i : Fin d) (t : ℝ),
      0 ≤ t → y-z = t • R (axis i) → z ∈ D.carrier)
    {u : Point d → E} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ U) (x : Fin d → ℝ) (i : Fin d) :
    D.carrier.indicator (fun y => ‖u y‖ₑ) (frame R x) ≤
      ∫⁻ t, D.carrier.indicator (fun y => ‖fderiv ℝ u y‖ₑ) (frame R (update x i t)) := by
  by_cases h : frame R x ∈ D.carrier
  · rw [indicator_of_mem h]
    by_cases hx : frame R x ∈ tsupport u
    · let L := frame R ∘ update x i
      have hd : ContDiff ℝ 1 L := (frame R).contDiff.comp (by convert contDiff_update 1 x i)
      have he : Topology.IsClosedEmbedding L :=
        (frame R).toHomeomorph.isClosedEmbedding.comp (isClosedEmbedding_update x i)
      have H := HasCompactSupport.eNorm_le_lintegral_Ici_deriv (hu.comp hd)
        (hc.comp_isClosedEmbedding he) (x i)
      simp only [comp_apply,L,update_eq_self] at H
      refine H.trans (le_trans ?_ (lintegral_mono_set (subset_univ (Iic (x i))) |>.trans_eq
        (by rw [Measure.restrict_univ])))
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      change ‖deriv (u ∘ L) t‖ₑ ≤ D.carrier.indicator (fun y => ‖fderiv ℝ u y‖ₑ) (L t)
      rw [fderiv_comp_deriv _ (hu.differentiable one_ne_zero _)
        (hd.differentiable one_ne_zero _),show deriv L t = _ from frame_deriv R x i t]
      by_cases hz : L t ∈ D.carrier
      · rw [indicator_of_mem hz]
        refine (ContinuousLinearMap.le_opENorm _ _).trans_eq ?_
        rw [← ofReal_norm (R _),R.norm_map,axis_norm,ENNReal.ofReal_one,mul_one]
      · have ht' : L t ∉ tsupport u := fun hy =>
          hz (hR _ ⟨h,hs hx⟩ _ (hs hy) i _ (sub_nonneg.mpr ht) (frame_update R x i t))
        rw [fderiv_of_notMem_tsupport ℝ ht']
        simp
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · simp [indicator_of_notMem h]

private theorem grid_control {p : ℝ} (hp : Real.HolderConjugate d p)
    (a b : (Fin d → ℝ) → ℝ≥0∞) (hb : Measurable b)
    (h : ∀ x i, a x ≤ ∫⁻ t, b (update x i t)) :
    (∫⁻ x, a x ^ p) ≤ (∫⁻ x, b x) ^ p := by
  have hd : (1 : ℝ) ≤ d-1 := by
    have h' : (2 : ℝ) ≤ d := mod_cast hp.lt
    linarith
  have hp' : Real.HolderConjugate (Fintype.card (Fin d)) p := by simpa
  have H := lintegral_prod_lintegral_pow_le (fun _ : Fin d => (volume : Measure ℝ)) hp' hb
  rw [← volume_pi, Fintype.card_fin] at H
  refine le_trans (lintegral_mono fun x => ?_) H
  calc
    _ = (a x ^ (1 / (d - 1 : ℝ))) ^ (d : ℝ) := by
      rw [← ENNReal.rpow_mul,hp.conjugate_eq]
      field_simp
    _ = ∏ _ : Fin d, a x ^ (1 / (d - 1 : ℝ)) := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      norm_cast
    _ ≤ _ := Finset.prod_le_prod fun i _ =>
      ENNReal.rpow_le_rpow (h x i) (by positivity)

open scoped NNReal in
theorem GridPatch.sobolev_one (hU : D.GridPatch U)
    {u : Point d → E} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ U) {p : ℝ≥0} (hp : NNReal.HolderConjugate d p) :
    eLpNorm u p D.bulk ≤ eLpNorm (fderiv ℝ u) 1 D.bulk := by
  obtain ⟨R,hR⟩ := hU
  let a := D.carrier.indicator (fun y => ‖u y‖ₑ)
  let b := D.carrier.indicator (fun y => ‖fderiv ℝ u y‖ₑ)
  have ha : Measurable a := hu.continuous.eNorm.measurable.indicator D.isOpen.measurableSet
  have hb : Measurable b := (hu.continuous_fderiv one_ne_zero).eNorm.measurable.indicator
    D.isOpen.measurableSet
  have H := grid_control (p := p) (by simpa using hp.coe) (a ∘ frame R) (b ∘ frame R)
    (hb.comp (frame R).continuous.measurable) (grid_line R hR hu hc hs)
  have hp0 : 0 < (p : ℝ) := hp.coe.symm.pos
  rw [eLpNorm_one_eq_lintegral_eNorm (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable,
    ← ENNReal.rpow_le_rpow_iff hp0,
    eLpNorm_nnreal_pow_eq_lintegral hp.symm.pos.ne' hu.continuous.aestronglyMeasurable]
  have he : (fun y => a y ^ (p : ℝ)) = D.carrier.indicator (fun y => ‖u y‖ₑ ^ (p : ℝ)) := by
    funext y
    by_cases hy : y ∈ D.carrier
    · simp [a,hy]
    · simp [a,hy,ENNReal.zero_rpow_of_pos hp0]
  simp only [comp_apply] at H
  rw [(frame_volume R).lintegral_comp (ha.pow_const (p : ℝ)),
    (frame_volume R).lintegral_comp hb,he,lintegral_indicator D.isOpen.measurableSet] at H
  unfold b at H
  rwa [lintegral_indicator D.isOpen.measurableSet] at H

end NavierStokes.Domain
