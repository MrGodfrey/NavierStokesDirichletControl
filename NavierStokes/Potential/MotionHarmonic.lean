module

public import NavierStokes.Potential.MotionNS

/-! # Vanishing of the vector Laplacian away from the control -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B : Set (Point d)}
  {A : Point d → Point d} {x : Point d}

theorem axis_component_deriv (h : DifferentiableAt ℝ A x) (i : Fin d) (v : Point d) :
    fderiv ℝ (fun y => A y i) x v = ⟪fderiv ℝ A x v,axis i⟫ := by
  have h' := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h.hasFDerivAt
  rw [show (fun y => A y i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ A from rfl,h'.fderiv]
  simp [axis,EuclideanSpace.inner_single_right]

private theorem second_inner {L : Point d → Point d →L[ℝ] Point d}
    (h : DifferentiableAt ℝ L x) (u v w : Point d) :
    fderiv ℝ (fun y => ⟪L y u,v⟫) x w = ⟪fderiv ℝ L x w u,v⟫ := by
  rw [fderiv_inner_apply ℝ (h.clm_apply (differentiableAt_const u)) (differentiableAt_const _),
    fderiv_clm_apply h (differentiableAt_const _)]
  simp

theorem SmoothSolenoidal.laplace_of_symmetric (h : D.SmoothSolenoidal A)
    (hx : x ∈ D.carrier)
    (hs : ∀ᶠ y in 𝓝 x, ContinuousLinearMap.adjoint (fderiv ℝ A y) = fderiv ℝ A y) :
    D.vectorLaplace A x = 0 := by
  have ha := h.smooth.contDiffAt (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)
  have hd := (ha.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let g := fun (i : Fin d) (y : Point d) => ⟪fderiv ℝ A y (axis i),axis i⟫
  have hg (i) : DifferentiableAt ℝ (g i) x :=
    (hd.clm_apply (differentiableAt_const _)).inner ℝ (differentiableAt_const _)
  have hz : (fun y => ∑ i, g i y) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact Eq.trans (Finset.sum_congr rfl fun i _ =>
      (axis_component_deriv (closure_diff_at h.smooth hy) i (axis i)).symm) (h.div y hy)
  have hz' := hz.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum (fun i _ => hg i),fderiv_const_apply] at hz'
  apply ext_inner_right ℝ
  intro v
  rw [D.vectorLaplace_eq A hx,sum_inner,inner_zero_left]
  have he := DFunLike.congr_fun hz' v
  rw [sum_apply] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  have hh : (fun y => ⟪fderiv ℝ A y (axis i),v⟫) =ᶠ[𝓝 x]
      fun y => ⟪fderiv ℝ A y v,axis i⟫ := by
    filter_upwards [hs] with y hy
    rw [← ContinuousLinearMap.adjoint_inner_right,hy,real_inner_comm]
  have hh' := DFunLike.congr_fun (hh.fderiv_eq (𝕜 := ℝ)) (axis i)
  rw [second_inner hd,second_inner hd,(ha.isSymmSndFDerivAt (by simp)).eq (axis i) v] at hh'
  unfold g
  rw [second_inner hd,fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hh'

theorem IsPotential.adjoint (h : D.IsPotential B A) (hx : x ∈ D.carrier)
    (hn : x ∉ closure B) :
    ContinuousLinearMap.adjoint (fderiv ℝ A x) = fderiv ℝ A x := by
  obtain ⟨f,hf,he⟩ := h.potential
  have hh : A =ᶠ[𝓝 x] gradient f := by
    filter_upwards [D.isOpen.mem_nhds hx,isClosed_closure.isOpen_compl.mem_nhds hn] with y hy hB
    rw [he ⟨subset_closure hy,fun h => hB (subset_closure h)⟩,gradientWithin,gradient,
      fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hy) subset_closure)]
  rw [hh.fderiv_eq]
  exact gradient_adjoint (hf.contDiffAt (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure))

theorem IsPotential.laplace (h : D.IsPotential B A) (hx : x ∈ D.carrier)
    (hn : x ∉ closure B) : D.vectorLaplace A x = 0 := by
  apply h.solenoidal.laplace_of_symmetric hx
  filter_upwards [D.isOpen.mem_nhds hx,isClosed_closure.isOpen_compl.mem_nhds hn] with y hy hB
  exact h.adjoint hy hB

end NavierStokes.Domain
