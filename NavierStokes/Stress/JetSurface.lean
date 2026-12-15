module

public import NavierStokes.Stress.JetAdjoint
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Formal adjoint for a smooth surface density

The graph area element is J(x) dx. Its density only needs to be smooth and
nonvanishing on the patch. All products involving the reciprocal have a
smooth extension by zero thanks to the support of the coefficients.
-/

@[expose] public section

namespace NavierStokes.Stress.HarmonicJet

noncomputable section

open Set MeasureTheory
open scoped ContDiff

variable {K U : Set Plane} {J h f : Scalar} {u : Row → Scalar}

def surfaceAdjoint (J : Scalar) (u : Row → Scalar) (h : Scalar) : Scalar :=
  fun x => adjoint u (h * J) x * (J x)⁻¹

theorem density_cancel (hj : ∀ x ∈ U, J x ≠ 0) (hs : tsupport h ⊆ U) :
    (fun x => h x * (J x)⁻¹) * J = h := by
  funext x
  rw [Pi.mul_apply]
  by_cases hx : x ∈ U
  · rw [mul_assoc, inv_mul_cancel₀ (hj x hx), mul_one]
  · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), zero_mul, zero_mul]

theorem surfaceAdjoint_identity (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hs : ∀ i, tsupport (u i) ⊆ K)
    (hJ : ContDiffOn ℝ ∞ J U) (hj : ∀ x ∈ U, J x ≠ 0)
    (hh : ContDiff ℝ ∞ h) (ht : tsupport h ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    (∫ x, h x * J x * op u f x) = ∫ x, surfaceAdjoint J u h x * J x * f x := by
  have hc : ContDiff ℝ ∞ (h * J) := SmoothKernel.smooth_cutoff ho h J hh ht hJ
  have he : surfaceAdjoint J u h * J = adjoint u (h * J) :=
    density_cancel hj ((adjoint_support hk.isClosed hs _).trans hku)
  change (∫ x, (h * J) x * op u f x) = ∫ x, (surfaceAdjoint J u h * J) x * f x
  rw [he, adjoint_identity ho hk hku hu hs hc hf]

theorem surfaceAdjoint_nonzero (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hs : ∀ i, tsupport (u i) ⊆ K)
    (hJ : ContDiffOn ℝ ∞ J U) (hj : ∀ x ∈ U, J x ≠ 0)
    (hn : ∃ i, ∃ x ∈ U, u i x ≠ 0) :
    ∃ ζ : Scalar, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ K ∧
      ContDiff ℝ ∞ (surfaceAdjoint J u ζ) ∧ tsupport (surfaceAdjoint J u ζ) ⊆ K ∧
      ∃ x ∈ U, surfaceAdjoint J u ζ x ≠ 0 := by
  obtain ⟨g, hg, ht, x, hx, hn'⟩ := adjoint_nonzero ho hk hku hu hs hn
  have hs' := adjoint_support hk.isClosed hs g
  have hj' := hJ.inv hj
  refine ⟨fun y => g y * (J y)⁻¹, SmoothKernel.smooth_cutoff ho _ _ hg (ht.trans hku) hj',
    tsupport_mul_subset_left.trans ht, ?_⟩
  unfold surfaceAdjoint
  rw [density_cancel hj (ht.trans hku)]
  exact ⟨SmoothKernel.smooth_cutoff ho _ _ (adjoint_smooth hu hg) (hs'.trans hku) hj',
    tsupport_mul_subset_left.trans hs', x, hx, mul_ne_zero hn' (inv_ne_zero (hj _ hx))⟩

/-- A nonzero compactly supported trace varies at a point inside its support. -/
theorem nonzero_derivative (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hn : ∃ x ∈ U, h x ≠ 0) :
    ∃ x ∈ tsupport h, fderiv ℝ h x ≠ 0 := by
  by_contra! hz
  have he (x : Plane) : fderiv ℝ h x = 0 := by
    by_cases hx : x ∈ tsupport h
    · exact hz x hx
    · exact image_eq_zero_of_notMem_tsupport (fun ht => hx (tsupport_fderiv_subset ℝ ht))
  obtain ⟨x, _, hx⟩ := hn
  apply (show IsCompact (tsupport h) from hc).ne_univ
  refine eq_univ_of_forall fun y => subset_tsupport h ?_
  change h y ≠ 0
  rwa [is_const_of_fderiv_eq_zero (hh.differentiable (by simp)) he y x]

/-- Local strict positivity suffices for a strictly positive weighted Dirichlet integral. -/
theorem positive_energy (ho : IsOpen U) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (ht : tsupport h ⊆ U) (hn : ∃ x ∈ U, h x ≠ 0) (hJ : ContinuousOn J U)
    (hj : ∀ x ∈ U, 0 < J x) :
    0 < ∫ x, J x * ‖fderiv ℝ h x‖ ^ 2 := by
  obtain ⟨x, hx, he⟩ := nonzero_derivative hh hc hn
  have hsub : tsupport (fun x => J x * ‖fderiv ℝ h x‖ ^ 2) ⊆ tsupport h := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hnot
    have hz : fderiv ℝ h y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h' => hnot (tsupport_fderiv_subset ℝ h'))
    apply hy
    simp [hz]
  have hcont : Continuous (fun x => J x * ‖fderiv ℝ h x‖ ^ 2) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport h
    · exact (hJ.continuousAt (ho.mem_nhds (ht hy))).mul
        (((hh.continuous_fderiv (by simp)).norm.pow 2).continuousAt)
    · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp (fun hz => hy (hsub hz))).symm
  refine integral_pos_of_integrable_nonneg_ne_zero hcont
    (hcont.integrable_of_hasCompactSupport
      ((show IsCompact (tsupport h) from hc).of_isClosed_subset (isClosed_tsupport _) hsub))
    ?_ (mul_ne_zero (hj x (ht hx)).ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr he)))
  intro y
  by_cases hy : y ∈ U
  · exact mul_nonneg (hj _ hy).le (sq_nonneg _)
  · exact le_of_eq (image_eq_zero_of_notMem_tsupport (fun hz => hy (ht (hsub hz)))).symm

/-- The local trace in Step 2 of lem:scalarcone, with variation for Step 3. -/
theorem exists_surface_trace {a b : Scalar} (ho : IsOpen U) (hne : U.Nonempty)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hJ : ContDiffOn ℝ ∞ J U) (hj : ∀ x ∈ U, J x ≠ 0) :
    ∃ (v : Row → Scalar) (ζ : Scalar), ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ U ∧ (∀ d, HarmonicOnPatch d U → op v (normalTrace a b d) = 0) ∧
      let ψ := surfaceAdjoint J v ζ
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      (∃ x ∈ U, ψ x ≠ 0) ∧ (∃ x ∈ U, fderiv ℝ ψ x ≠ 0) ∧
      ∀ d, HarmonicOnPatch d U → (∫ x, ψ x * J x * normalTrace a b d x) = 0 := by
  obtain ⟨B, v, hk, hku, h, hn, he⟩ := annihilator ho hne ha hb
  have hu := fun i => (h i).1
  have hs := fun i => (h i).2
  obtain ⟨ζ, hc, ht, hp, ht', hn'⟩ := surfaceAdjoint_nonzero ho hk hku hu hs hJ hj hn
  have hzero (d) (hd : HarmonicOnPatch d U) : op v (normalTrace a b d) = 0 :=
    funext (he d hd)
  have hcomp : HasCompactSupport (surfaceAdjoint J v ζ) :=
    hk.of_isClosed_subset (isClosed_tsupport _) ht'
  obtain ⟨x, hx, hx'⟩ := nonzero_derivative hp hcomp hn'
  refine ⟨v, ζ, hc, hk.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hku, hzero,
    hp, hcomp, ht'.trans hku, hn', ⟨x, hku (ht' hx), hx'⟩, fun d hd => ?_⟩
  have hd' : ContDiffOn ℝ ∞ (normalTrace a b d) U := weighted_smooth ho ha hb hd.1 0
  rw [← surfaceAdjoint_identity ho hk hku hu hs hJ hj hc (ht.trans hku) hd', hzero d hd]
  simp

end
end NavierStokes.Stress.HarmonicJet
