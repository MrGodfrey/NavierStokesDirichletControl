module

public import NavierStokes.Stress.SpinWave

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Stress.External.Rigid

open Domain NavierStokes.Potential

variable {D : Domain 3} {p : Point 3} {f g : Point 3 → ℝ} {H J : 𝓓(D.region, ℝ)}

/-- The horizontal normal component n₁ is a rotation derivative of n₂
on a wall invariant under unit-speed rigid rotation. -/
theorem normal_primitive (hp : p ∈ tangentMotions D field) (hu : p 2 = 1) :
    ∃ r : Point 3 → ℝ, ContDiff ℝ ∞ r ∧
      ∀ x ∈ frontier D.carrier, act p r x = ⟪D.normal x,axis 0⟫ := by
  obtain ⟨r,hr,_,he⟩ := D.radius_exists
  have hg (x) (hx : x ∈ frontier D.carrier) : gradient r x = D.normal x := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left,(he x hx).2]
  refine ⟨fun y => ⟪gradient r y,axis 1⟫,(grad_regular hr).inner ℝ contDiff_const,?_⟩
  intro x hx
  have hz : fderiv ℝ (act p r) x (D.normal x) = 0 := by
    have hd := ((grad_regular hr).inner ℝ (grad_regular hr)).differentiable (by simp) x
    have h := tangent_deriv_zero hx (show ⟪D.normal x,field p x⟫ = 0 from hp ⟨x,hx⟩)
      (hd.sub_const 1) (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hg y hy,real_inner_self_eq_norm_sq,D.normal_unit hy,one_pow,sub_self])
    rw [(hd.hasFDerivAt.sub_const 1).fderiv] at h
    change act p (fun y => ⟪gradient r y,gradient r y⟫) x = 0 at h
    rwa [act_gradient p hr hr,hg x hx,add_self_eq_zero] at h
  have ht := tangent_deriv_zero hx (D.wallAxis_tangent 1 hx)
    ((act_smooth p hr).differentiable (by simp) x) (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [act,(he y hy).2]
      exact hp ⟨y,hy⟩)
  rw [wallAxis,D.normalExtension_eq hx,map_sub,map_smul,hz,smul_zero,sub_zero,
    act_gradient_pair p hr,hg x hx,(field_deriv p x).fderiv,hu,one_smul,
    show turn (axis 1) = -axis 0 by simp [turn,axis,EuclideanSpace.single,EuclideanSpace.proj],
    inner_neg_right,neg_add_eq_zero] at ht
  rw [act,fderiv_inner_apply ℝ ((grad_regular hr).differentiable (by simp) x)
    (differentiableAt_const _)]
  simp [ht]

theorem invariant_moment (hp : p ∈ tangentMotions D field) (hu : p 2 = 1)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x ∈ frontier D.carrier, gradient (act p f) x = 0) :
    (∫ x, ⟪D.normal x,axis 0⟫ * ‖gradient f x‖ ^ 2 ∂D.surface) = 0 := by
  obtain ⟨r,hr,he⟩ := normal_primitive hp hu
  have hs := act_skew hp ((grad_regular hf).inner ℝ (grad_regular hf)) hr
  have h : (∫ x, r x * act p (fun y => ⟪gradient f y,gradient f y⟫) x ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    rw [act_gradient p hf hf,← inner_gradient_left,hz x hx]
    simp
  rw [h,neg_zero] at hs
  rw [← hs]
  apply integral_congr_ae
  filter_upwards [D.ae_boundary] with x hx
  rw [he x hx,real_inner_self_eq_norm_sq,mul_comm]

def spinEnergy (D : Domain 3) (p : Point 3) (f : Point 3 → ℝ) : ℝ :=
  ∫ x, ‖gradient (act p f) x‖^2 ∂D.surface

theorem positive_spin {Q : Set (Point 3)} (hQ : D.IsInteriorControl Q)
    (hp : p ∈ tangentMotions D field) (hu : p 2 = 1) :
    ∃ (H : 𝓓(D.region, ℝ)) (f : Point 3 → ℝ), tsupport H ⊆ Q ∧ WaveRep D H f ∧
      0 < spinEnergy D p f := by
  have hn : axis 0 ∉ tangentMotions D field := by
    intro ha
    let a : tangent D := ⟨axis 0,ha⟩
    have he : rate D a = rate D 0 := by
      rw [map_zero]
      change (axis 0 : Point 3) 2 = 0
      simp [axis,EuclideanSpace.single]
    have h : (axis 0 : Point 3) = 0 := congrArg Subtype.val (rate_injective D he)
    have ht := congrArg (fun x : Point 3 => x 0) h
    simp [axis,EuclideanSpace.single] at ht
  obtain ⟨H,hneg⟩ := negative_source D hQ (axis 0) hn
  obtain ⟨f,hf⟩ := waveRep_exists H.val
  refine ⟨H.val,f,H.property,hf,?_⟩
  have hne : ∃ x ∈ frontier D.carrier, gradient (act p f) x ≠ 0 := by
    by_contra! hz
    have he : (∫ x, ⟪D.normal x,field (axis 0) x⟫ *
        ‖D.testVelocity (D.waveSource (axis 2) H.val) x‖^2 ∂D.surface) = 0 := by
      rw [← invariant_moment hp hu hf.regular hz]
      apply integral_congr_ae
      filter_upwards [D.ae_boundary] with x hx
      rw [hf.velocity (frontier_subset_closure hx)]
      simp [field_apply,axis,EuclideanSpace.single]
    have hm := scalarMoment_wall D H.val (axis 0)
    rw [D.wallEnergy_ae _ _ _ (D.neumannWall_test _),he,mul_zero] at hm
    exact hneg.ne (eq_zero_of_ne_zero_of_mul_left_eq_zero
      (NNReal.coe_pos.mpr (Area.surfaceScale_pos 3)).ne' hm)
  obtain ⟨x,hx,hne⟩ := hne
  rw [spinEnergy,← area_integral]
  have hc := (((grad_regular (act_smooth p hf.regular)).continuous.comp
    (continuous_subtype_val (p := fun x => x ∈ frontier D.carrier))).norm.pow 2)
  have : CompactSpace (frontier D.carrier) := isCompact_iff_compactSpace.mp D.compact_boundary
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => sq_nonneg _) (x := ⟨x,hx⟩) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

end NavierStokes.Stress.External.Rigid
