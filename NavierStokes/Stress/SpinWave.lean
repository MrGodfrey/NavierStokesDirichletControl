module

public import NavierStokes.Stress.SpinLaplacian

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Stress.External.Rigid

open Domain NavierStokes.Potential

variable {D : Domain 3} {p : Point 3} {f g : Point 3 → ℝ} {H J : 𝓓(D.region, ℝ)}

/-- Ambient representative of the potential up to an arbitrary constant. -/
structure WaveRep (D : Domain 3) (H : 𝓓(D.region, ℝ)) (f : Point 3 → ℝ) : Prop where
  regular : ContDiff ℝ ∞ f
  wall : Neumann D f
  source : EqOn (NavierStokes.Potential.lap f) (D.waveSource (axis 2) H) D.carrier

theorem waveRep_exists (H : 𝓓(D.region, ℝ)) : ∃ f, WaveRep D H f := by
  let ψ := D.waveSource (axis 2) H
  obtain ⟨f,hf,_,he⟩ := D.extend_closure (D.testPotential_smooth ψ).1
  refine ⟨f,hf,?_,?_⟩
  · intro x hx
    have hm := frontier_subset_closure hx
    have h := D.testPotential_normal ψ hx
    rwa [fderivWithin_congr' he hm,
      fderivWithin_eq_fderiv (D.uniqueDiffOn_closure _ hm) (hf.differentiable (by simp) x)] at h
  intro x hx
  rw [← D.testPotential_laplace ψ (D.waveSource_mean (axis 2) H) hx]
  apply Finset.sum_congr rfl
  intro i _
  have h : dir (axis i) f =ᶠ[𝓝 x] dir (axis i) (D.testPotential ψ) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    have e : D.testPotential ψ =ᶠ[𝓝 y] f :=
      he.eventuallyEq_of_mem (mem_of_superset (D.isOpen.mem_nhds hy) subset_closure)
    rw [dir,dir,e.fderiv_eq]
  exact DFunLike.congr_fun h.fderiv_eq _

theorem WaveRep.velocity (h : WaveRep D H f) {x : Point 3} (hx : x ∈ closure D.carrier) :
    D.testVelocity (D.waveSource (axis 2) H) x = gradient f x := by
  let ψ := D.waveSource (axis 2) H
  have hb : ⇑(D.testScalar ψ) =ᵐ[D.bulk] NavierStokes.Potential.lap f := by
    filter_upwards [D.testScalar_ae ψ,ae_restrict_mem D.isOpen.measurableSet] with y hy hΩ
    exact hy.trans (h.source hΩ).symm
  obtain ⟨_,c,he⟩ := D.neumann_ambient h.regular h.wall hb
  have hd := h.regular.differentiable (by simp) x
  apply ext_inner_right ℝ
  intro v
  rw [testVelocity,inner_gradientWithin_left,inner_gradient_left,testPotential,
    fderivWithin_congr' he hx,
    fderivWithin_eq_fderiv (D.uniqueDiffOn_closure _ hx) (hd.sub_const c),
    (hd.hasFDerivAt.sub_const c).fderiv]

theorem WaveRep.boundary (h : WaveRep D H f) {x : Point 3} (hx : x ∈ frontier D.carrier) :
    D.waveVelocity (axis 2) H x = gradient f x := by
  rw [D.waveVelocity_wall _ _ hx,h.velocity (frontier_subset_closure hx)]

theorem WaveRep.spin (h : WaveRep D H f) (hp : p ∈ tangentMotions D field) :
    WaveRep D (spinInput p H) (act p f) := by
  refine ⟨act_smooth p h.regular,act_neumann hp h.regular h.wall,?_⟩
  intro x hx
  rw [lap_act p h.regular,D.waveSource_apply]
  change _ = -dir (axis 2) (act p H) x
  rw [vertical_act p H.contDiff]
  have he : NavierStokes.Potential.lap f =ᶠ[𝓝 x] -(dir (axis 2) H) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [h.source hy,D.waveSource_apply]; rfl
  rw [act,he.fderiv_eq,fderiv_neg]; rfl

theorem WaveRep.scale (h : WaveRep D H f) (a : ℝ) : WaveRep D (a • H) (a • f) := by
  have hd := h.regular.differentiable (by simp)
  refine ⟨contDiff_const.smul h.regular,?_,?_⟩
  · intro x hx
    rw [fderiv_const_smul (hd x),smul_apply,h.wall x hx,smul_zero]
  intro x hx
  rw [map_smul]
  change _ = a * D.waveSource (axis 2) H x
  rw [← h.source hx,NavierStokes.Potential.lap,NavierStokes.Potential.lap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : dir (axis i) (a • f) = a • dir (axis i) f := by
    funext y
    rw [dir,fderiv_const_smul (hd y)]
    rfl
  rw [he,dir,fderiv_const_smul ((dir_smooth _ h.regular).differentiable (by simp) x)]
  rfl

end NavierStokes.Stress.External.Rigid
