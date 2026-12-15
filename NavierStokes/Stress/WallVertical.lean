module

public import NavierStokes.Stress.WallExtension
public import NavierStokes.Spaces.Flatten
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Vertical tangency and wall derivatives

We differentiate along wall curves obtained by inverting a flattening chart.
The symmetry of the second derivative of a local defining function implies
symmetry of the differential of the normal on tangent directions.
-/

@[expose] public section

namespace NavierStokes.Stress.External

noncomputable section

open Set Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

variable {D : Domain 3} {x v w : Point 3}

theorem wall_curve (hx : x ∈ frontier D.carrier) (hv : ⟪D.normal x,v⟫ = 0) :
    ∃ c : ℝ → Point 3, c 0 = x ∧ HasDerivAt c v 0 ∧
      ∀ᶠ t in 𝓝 0, c t ∈ frontier D.carrier := by
  obtain ⟨P⟩ := Domain.flatChart_exists hx
  have ht := P.e.map_source P.center
  rw [P.origin] at ht
  have hz : P.e.symm 0 = x := by rw [← P.origin, P.e.left_inv P.center]
  have he : HasFDerivAt P.e (ContinuousLinearEquiv.refl ℝ (Point 3) : Point 3 →L[ℝ] Point 3)
      (P.e.symm 0) := by rw [hz]; exact P.derivative
  have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hi := P.e.hasFDerivAt_symm ht he
  refine ⟨P.e.symm ∘ (fun t : ℝ => t • v), by simp [hz], ?_, ?_⟩
  · have hi' : HasFDerivAt P.e.symm (ContinuousLinearMap.id ℝ _) ((0 : ℝ) • v) := by
      rw [zero_smul]; exact hi
    exact hi'.comp_hasDerivAt 0 hd
  have ht' : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ P.e.target :=
    hd.continuousAt.preimage_mem_nhds (P.e.open_target.mem_nhds (by simpa using ht))
  filter_upwards [ht'] with t hy
  apply (P.wall _ (P.e.map_target hy)).mpr
  rw [P.e.right_inv hy, inner_smul_right, hv, mul_zero]

theorem tangent_deriv_zero {f : Point 3 → ℝ} (hx : x ∈ frontier D.carrier)
    (hv : ⟪D.normal x,v⟫ = 0) (hf : DifferentiableAt ℝ f x)
    (hz : ∀ᶠ y in 𝓝[frontier D.carrier] x, f y = 0) : fderiv ℝ f x v = 0 := by
  obtain ⟨c, hc, hd, hw⟩ := wall_curve hx hv
  have ht : Tendsto c (𝓝 0) (𝓝[frontier D.carrier] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hc] using hd.continuousAt.tendsto, hw⟩
  have hf' : HasFDerivAt f (fderiv ℝ f x) (c 0) := hc.symm ▸ hf.hasFDerivAt
  exact ((hf'.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
    (show (fun _ => (0 : ℝ)) =ᶠ[𝓝 0] f ∘ c from (ht.eventually hz).mono
      (fun _ h => h.symm))).unique (hasDerivAt_const _ _)

theorem tangent_normal_deriv (hx : x ∈ frontier D.carrier)
    (hv : ⟪D.normal x,v⟫ = 0)
    {N : Point 3 → Point 3} (hd : DifferentiableAt ℝ N x)
    (hn : ∀ᶠ y in 𝓝[frontier D.carrier] x, N y = D.normal y) :
    ⟪fderiv ℝ N x v, D.normal x⟫ = 0 := by
  obtain ⟨c, hc, hdc, hw⟩ := wall_curve hx hv
  have ht : Tendsto c (𝓝 0) (𝓝[frontier D.carrier] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hc] using hdc.continuousAt.tendsto, hw⟩
  have hm : IsLocalMax (fun t => ⟪N (c t), D.normal x⟫) 0 := by
    filter_upwards [ht.eventually hn, hw] with t he hy
    rw [he, hc, hn.self_of_nhdsWithin hx, real_inner_self_eq_norm_sq, D.normal_unit hx, one_pow]
    exact real_inner_le_one_of_norm_eq_one (D.normal_unit hy) (D.normal_unit hx)
  have hd' : HasFDerivAt N (fderiv ℝ N x) (c 0) := by rw [hc]; exact hd.hasFDerivAt
  simpa using hm.hasDerivAt_eq_zero
    ((hd'.comp_hasDerivAt 0 hdc).inner ℝ (hasDerivAt_const _ (D.normal x)))

def unitField (ρ : Point 3 → ℝ) (x : Point 3) := ‖gradient ρ x‖⁻¹ • gradient ρ x

variable {ρ : Point 3 → ℝ}

theorem gradient_diff (hs : ContDiffAt ℝ ∞ ρ x) : DifferentiableAt ℝ (gradient ρ) x :=
  (toDual ℝ (Point 3)).symm.differentiableAt.comp x
    ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))

theorem unitField_diff (hs : ContDiffAt ℝ ∞ ρ x) (hg : gradient ρ x ≠ 0) :
    DifferentiableAt ℝ (unitField ρ) x :=
  (((gradient_diff hs).norm ℝ hg).inv (norm_ne_zero_iff.mpr hg)).smul (gradient_diff hs)

theorem unitField_pair (hs : ContDiffAt ℝ ∞ ρ x) (hg : gradient ρ x ≠ 0)
    (hw : ⟪unitField ρ x,w⟫ = 0) :
    ⟪fderiv ℝ (unitField ρ) x v, w⟫ =
      ‖gradient ρ x‖⁻¹ * fderiv ℝ (fderiv ℝ ρ) x v w := by
  have he : (fun y => ⟪unitField ρ y,w⟫) =
      (fun y => ‖gradient ρ y‖⁻¹) * (fun y => fderiv ℝ ρ y w) := by
    funext y
    rw [unitField, real_inner_smul_left, inner_gradient_left]
    rfl
  rw [unitField, real_inner_smul_left, inner_gradient_left] at hw
  have h0 := (mul_eq_zero.mp hw).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hg))
  have hh := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hi : DifferentiableAt ℝ (fun y => ‖gradient ρ y‖⁻¹) x := ((gradient_diff hs).norm ℝ hg).inv (norm_ne_zero_iff.mpr hg)
  have h := fderiv_inner_apply (𝕜 := ℝ) (unitField_diff hs hg)
    (differentiableAt_const w) v
  rw [he, fderiv_mul hi (hh.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply hh (differentiableAt_const _)] at h
  simpa [h0] using h.symm

theorem unitField_symm (hs : ContDiffAt ℝ ∞ ρ x) (hg : gradient ρ x ≠ 0)
    (hv : ⟪unitField ρ x,v⟫ = 0) (hw : ⟪unitField ρ x,w⟫ = 0) :
    ⟪fderiv ℝ (unitField ρ) x v, w⟫ = ⟪fderiv ℝ (unitField ρ) x w, v⟫ := by
  rw [unitField_pair hs hg hw, unitField_pair hs hg hv,
    (hs.isSymmSndFDerivAt (by simp)).eq v w]

/-- If a constant direction is tangent throughout a neighborhood of a
wall point, the derivative of the local unit normal in that direction vanishes. -/
theorem normal_stationary (hx : x ∈ frontier D.carrier)
    (hv : ∀ᶠ y in 𝓝[frontier D.carrier] x, ⟪D.normal y,v⟫ = 0) :
    ∃ N : Point 3 → Point 3, DifferentiableAt ℝ N x ∧
      (∀ᶠ y in 𝓝[frontier D.carrier] x, N y = D.normal y) ∧ fderiv ℝ N x v = 0 := by
  obtain ⟨U, f, ho, hu, hs, _, hb⟩ := D.charts x hx
  have hf := hs.contDiffAt (ho.mem_nhds hu)
  have hg := (hb x ⟨hu,hx⟩).2.1
  have hd := unitField_diff hf hg
  have hn : ∀ᶠ y in 𝓝[frontier D.carrier] x, unitField f y = D.normal y := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu), self_mem_nhdsWithin]
      with y hy hy' using (hb y ⟨hy,hy'⟩).2.2.symm
  refine ⟨unitField f, hd, hn, ?_⟩
  let w := fderiv ℝ (unitField f) x v
  have hv' := hv.self_of_nhdsWithin hx
  have hw : ⟪D.normal x,w⟫ = 0 := by
    rw [real_inner_comm]
    exact tangent_normal_deriv hx hv' hd hn
  have hzero := tangent_deriv_zero hx hw (hd.inner (𝕜 := ℝ) (differentiableAt_const v))
    (by filter_upwards [hn, hv] with y hy hy' using (by rw [hy, hy']))
  rw [fderiv_inner_apply ℝ hd (differentiableAt_const v)] at hzero
  have hn' := hn.self_of_nhdsWithin hx
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [unitField_symm hf hg (hn'.symm ▸ hv' : ⟪unitField f x,v⟫ = 0)
    (hn'.symm ▸ hw : ⟪unitField f x,w⟫ = 0)]
  simpa using hzero

theorem tangent_extremum {f : Point 3 → ℝ} (hx : x ∈ frontier D.carrier)
    (hv : ⟪D.normal x,v⟫ = 0) (hf : DifferentiableAt ℝ f x)
    (hm : ∀ᶠ y in 𝓝[frontier D.carrier] x, f y ≤ f x) : fderiv ℝ f x v = 0 := by
  obtain ⟨c, hc, hd, hw⟩ := wall_curve hx hv
  have ht : Tendsto c (𝓝 0) (𝓝[frontier D.carrier] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hc] using hd.continuousAt.tendsto, hw⟩
  have he : IsLocalMax (f ∘ c) 0 := by
    filter_upwards [ht.eventually hm] with y hy
    simpa only [Function.comp_apply, hc] using hy
  have hf' : HasFDerivAt f (fderiv ℝ f x) (c 0) := by rw [hc]; exact hf.hasFDerivAt
  exact he.hasDerivAt_eq_zero (hf'.comp_hasDerivAt 0 hd)

/-- The extremum of height plus a sufficiently large multiple of the normal
speed is in its strict positive set. At such a point vertical tangency
throughout the positive set would give a derivative of one at a maximum. -/
theorem positive_vertical (K : C(Point 3, Point 3)) (hd : Differentiable ℝ K)
    (hk : ∀ y, fderiv ℝ K y (axis 2) = 0)
    (hp : ∃ y : Boundary D, 0 < normalSpeed D K y) :
    ∃ y : Boundary D, 0 < normalSpeed D K y ∧ D.normal y.val 2 ≠ 0 := by
  obtain ⟨a, ha⟩ := hp
  let H : Point 3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  let G (y : Point 3) := ⟪D.normal y, K y⟫
  change 0 < G a.val at ha
  have hg : ContinuousOn G (frontier D.carrier) :=
    D.normal_continuousOn.inner (𝕜 := ℝ) K.continuous.continuousOn
  obtain ⟨z, _, hz⟩ := D.compact_boundary.exists_isMaxOn ⟨_, a.property⟩ H.continuous.continuousOn
  let C := (H z - H a.val + 1) / G a.val
  have hc : 0 < C := div_pos (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hz a.property))
    one_pos) ha
  obtain ⟨x, hx, hm⟩ := D.compact_boundary.exists_isMaxOn ⟨_, a.property⟩
    (H.continuous.continuousOn.add ((continuousOn_const (c := C)).mul hg))
  have hx' : 0 < G x := by
    have he : H a.val + C * G a.val ≤ H x + C * G x := hm a.property
    have he' : C * G a.val = H z - H a.val + 1 := div_mul_cancel₀ _ ha.ne'
    have hh : H x ≤ H z := hz hx
    by_contra! h
    linarith only [he, he', hh, mul_nonpos_of_nonneg_of_nonpos hc.le h]
  by_contra! hn
  have hv : ∀ᶠ y in 𝓝[frontier D.carrier] x, ⟪D.normal y,axis 2⟫ = 0 := by
    filter_upwards [(hg x hx).eventually (lt_mem_nhds hx'), self_mem_nhdsWithin] with y hy hw
    rw [real_inner_comm, axis, EuclideanSpace.inner_single_left]
    simp [hn ⟨y,hw⟩ hy]
  obtain ⟨N, hN, he, h0⟩ := normal_stationary hx hv
  have hinner := hN.inner (𝕜 := ℝ) (hd x)
  have hmul := (differentiableAt_const C).mul hinner
  have hext := tangent_extremum hx (hv.self_of_nhdsWithin hx)
    (H.differentiableAt.add hmul) (by
      filter_upwards [he, self_mem_nhdsWithin] with y hy hw
      simp only [Pi.add_apply, Pi.mul_apply, hy, he.self_of_nhdsWithin hx]
      exact hm hw)
  rw [fderiv_add H.differentiableAt hmul, H.fderiv, fderiv_mul (differentiableAt_const C)
    hinner] at hext
  have h0' := fderiv_inner_apply ℝ hN (hd x) (axis 2)
  rw [h0, hk, inner_zero_right, inner_zero_left, add_zero] at h0'
  have h1 : H (axis 2) = 1 := by
    change (axis 2 : Point 3) 2 = 1
    simp [axis, EuclideanSpace.single]
  simp [h0', h1] at hext

/-- Total flux zero and non-tangency supply a strict positive point. -/
theorem positive_of_flux (K : C(Point 3, Point 3))
    (flux : (∫ y, normalSpeed D K y ∂area D) = 0)
    (hn : ¬ ∀ y, normalSpeed D K y = 0) :
    ∃ y, 0 < normalSpeed D K y := by
  by_contra! h
  push Not at hn
  obtain ⟨x, hx⟩ := hn
  have hc := (normalSpeed D K).continuous.neg
  have hp : 0 < ∫ y, -(normalSpeed D K y) ∂area D :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun y => neg_nonneg.mpr (h y)) (neg_ne_zero.mpr hx)
  rw [MeasureTheory.integral_neg, flux, neg_zero] at hp
  exact lt_irrefl _ hp

end
end NavierStokes.Stress.External
