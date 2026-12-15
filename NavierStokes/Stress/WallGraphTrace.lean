module

public import NavierStokes.Stress.WallGraphArea

/-! # Local Neumann extension and approximation of a nonconstant graph trace -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Stress.External.WallPatch

open HarmonicJet NavierStokes.Potential

variable {D : Domain 3} (P : WallPatch D)
    {V : Set (Point 3)} {ψ : Scalar}

theorem local_neumann (ho : IsOpen V) (hm : MapsTo P.param P.U V)
    (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ P.U) :
    ∃ f : Point 3 → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ V ∧
      (∀ y ∈ frontier D.carrier, fderiv ℝ f y (D.normal y) = 0) ∧
      (∀ x ∈ P.U, f (P.param x) = ψ x) ∧
      (∀ y : Boundary D, y ∉ P.graph '' P.U → f y.val = 0) ∧
      ∀ y : Boundary D, gradient f y.val = P.grad ψ h hc ht y := by
  obtain ⟨F,hF,_,he,hz,hg⟩ := P.ambient_extension h hc ht
  obtain ⟨r,hr,_,hw⟩ := D.radius_exists
  let a := fun y => fderiv ℝ F y (D.normalExtension y)
  let g := fun y => F y - r y * a y
  have ha : ContDiff ℝ ∞ a := (hF.fderiv_right (by simp)).clm_apply D.normalExtension_smooth
  have hs : ContDiff ℝ ∞ g := hF.sub (hr.mul ha)
  have heq (y : Boundary D) : g y.val = F y.val := by simp [g,(hw _ y.property).1]
  have hgrad (y : Boundary D) : gradient g y.val = P.grad ψ h hc ht y := by
    rw [hg]
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left,tangentPart,inner_sub_left,real_inner_smul_left,
      ← real_inner_comm (D.normal y.val) (gradient F y.val),inner_gradient_left,inner_gradient_left]
    rw [show g = (fun y => F y - r y * a y) from rfl,
      fderiv_fun_sub (hF.differentiable (by simp) _) ((hr.mul ha).differentiable (by simp) _),
      fderiv_fun_mul (hr.differentiable (by simp) _) (ha.differentiable (by simp) _)]
    simp [a,D.normalExtension_eq y.property,(hw _ y.property).1,(hw _ y.property).2]
  let K := P.param '' tsupport ψ
  have hk : IsCompact K := hc.isCompact.image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn (P.cont.mono ht))
  obtain ⟨χ,U,hχ,_,hχs,_,hu,hku,h1⟩ :=
    smooth_plateau hk ho ((hm.mono_left ht).image_subset)
  let f := χ * g
  have hv (y : Boundary D) (hy : y.val ∉ K) : g y.val = 0 := by
    rw [heq]
    by_cases hy' : y ∈ P.graph '' P.U
    · obtain ⟨x,hx,rfl⟩ := hy'
      rw [he x hx]
      exact image_eq_zero_of_notMem_tsupport (fun h' => hy (mem_image_of_mem _ h'))
    exact image_eq_zero_of_notMem_tsupport (hz y hy')
  have he' (y : Boundary D) : f y.val = F y.val := by
    by_cases hy : y.val ∈ K
    · simp [f,h1 _ (hku hy),heq]
    rw [← heq,hv y hy]
    simp [f,hv y hy]
  have hd (y : Boundary D) : gradient f y.val = P.grad ψ h hc ht y := by
    by_cases hy : y.val ∈ K
    · have hi : f =ᶠ[𝓝 y.val] g := by
        filter_upwards [hu.mem_nhds (hku hy)] with z hz'
        simp [f,h1 z hz']
      exact hi.gradient_eq.trans (hgrad y)
    have hz' : P.grad ψ h hc ht y = 0 := by
      by_contra hn
      obtain ⟨p,hp,hpy⟩ := P.lift_support hc ht (subset_tsupport _ hn)
      exact hy ⟨p,hp,congrArg Subtype.val hpy⟩
    apply ext_inner_right ℝ
    intro v
    have hm : fderiv ℝ g y.val v = 0 := by rw [← inner_gradient_left,hgrad,hz',inner_zero_left]
    rw [inner_gradient_left,fderiv_mul (hχ.differentiable (by simp) _)
      (hs.differentiable (by simp) _),add_apply,smul_apply,smul_apply,hm,hv y hy,hz']
    simp
  refine ⟨f,hχ.mul hs,tsupport_mul_subset_left.trans hχs,?_,?_,?_,hd⟩
  · intro y hy
    let z : Boundary D := ⟨y,hy⟩
    rw [← inner_gradient_left,real_inner_comm,show gradient f y = _ from hd z,hg]
    exact tangentPart_orthogonal z _
  · exact fun x hx => (he' _).trans (he x hx)
  exact fun y hy => (he' y).trans (image_eq_zero_of_notMem_tsupport (hz y hy))


theorem negative_trace {Q : Set (Point 3)} (hQ : D.IsInteriorControl Q)
    (hP : ContDiffOn ℝ ∞ P.param P.U) (hs : P.SmoothNormal)
    (ho : IsOpen V) (hi : D.Inward V) (hm : MapsTo P.param P.U V)
    (k : C(Boundary D, ℝ)) (hk : ∀ x ∈ P.U, 0 < k (P.graph x)) :
    ∃ f : Point 3 → ℝ, ContDiff ℝ ∞ f ∧
      (∀ y ∈ frontier D.carrier, fderiv ℝ f y (D.normal y) = 0) ∧
      D.neumannWall (D.ambient (NavierStokes.Potential.lap f)) ∈
        (D.wallRange Q (axis 2)).topologicalClosure ∧
      -(1/4 : ℝ) * (∫ y, k y * ‖gradient f y.val‖ ^ 2 ∂area D) < 0 := by
  obtain ⟨ψ,hψ,hc,ht,hn,he⟩ :=
    exists_weighted_test P.ho P.hne (hs 0) (hs 1) (P.jac_smooth hP)
  obtain ⟨f,hf,hv,hw,ha,hb,hg⟩ := P.local_neumann ho hm hψ hc ht
  refine ⟨f,hf,hw,Domain.wallRange_closure hQ hi hf hw hv ?_,?_⟩
  · intro g h hΔ
    rw [P.local_pairing hP ho hm ht ha hb h hΔ,he _ (P.graph_harmonic hP ho hm h hΔ).1,
      mul_zero]
  simp_rw [hg]
  exact P.grad_neg k hk hψ hc ht hn

end NavierStokes.Stress.External.WallPatch
