module

public import NavierStokes.Potential.RungeWall
public import NavierStokes.Potential.RungeCorrection

/-! # Solenoidal fields equal to harmonic gradients outside the control -/

@[expose] public section

open Set Filter MeasureTheory Metric Topology
open scoped Distributions ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

/-- Spatial fields of (pot), with the one-sided gradient at the wall. -/
structure IsPotential (B : Set (Point d)) (A : Point d → Point d) : Prop where
  smooth : ContDiffOn ℝ ∞ A (closure D.carrier)
  div : ∀ x ∈ D.carrier, ∑ i, fderiv ℝ (fun y => A y i) x (axis i) = 0
  tangent : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0
  potential : ∃ F : Point d → ℝ, ContDiffOn ℝ ∞ F (closure D.carrier) ∧
    EqOn A (gradientWithin F (closure D.carrier)) (closure D.carrier \ B)

variable [NeZero d]

theorem testPotential_mass (ψ : 𝓓(D.region, ℝ)) :
    (∫ x, D.testPotential ψ x ∂D.bulk) = 0 := by
  rw [integral_congr_ae (D.testPotential_smooth ψ).2, ← D.scalarMass_eq,D.neumann_mass]

theorem testVelocity_div (ψ : 𝓓(D.region, ℝ)) (hz : (∫ y, ψ y) = 0)
    {x : Point d} (hx : x ∈ D.carrier) :
    ∑ i, fderiv ℝ (fun y => D.testVelocity ψ y i) x (axis i) = ψ x := by
  rw [← D.testPotential_laplace ψ hz hx]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => D.testVelocity ψ y i) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (D.testPotential ψ) y (axis i)) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [D.testVelocity_eq ψ hy,← inner_gradient_left]
    simp [ -inner_gradient_left,axis,EuclideanSpace.inner_single_right]
  rw [he.fderiv_eq]

theorem corrected_potential {c : Point d} {r : ℝ} (hr : 0 < r)
    (hb : ball c r ⊆ D.carrier) (ψ : 𝓓(D.region, ℝ))
    (hs : tsupport ψ ⊆ ball c r) (hz : (∫ y, ψ y) = 0) :
    ∃ A : Point d → Point d, D.IsPotential (ball c r) A ∧
      EqOn A (D.testVelocity ψ) (ball c r)ᶜ := by
  obtain ⟨C,hC,_,ht,hdiv⟩ := Pressure.ball_correction ψ.contDiff ψ.hasCompactSupport hr hs hz
  have hA : EqOn (D.testVelocity ψ - C) (D.testVelocity ψ) (ball c r)ᶜ := by
    intro x hx
    rw [Pi.sub_apply,image_eq_zero_of_notMem_tsupport (f := C) (fun h => hx (ht h)),sub_zero]
  refine ⟨_,⟨(D.testVelocity_smooth ψ).sub hC.contDiffOn,?_,?_,
    ⟨D.testPotential ψ,(D.testPotential_smooth ψ).1,fun x hx => hA hx.2⟩⟩,hA⟩
  · intro x hx
    have hd (i : Fin d) : DifferentiableAt ℝ (fun y => D.testVelocity ψ y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (((D.testVelocity_smooth ψ).mono subset_closure).contDiffAt
          (D.isOpen.mem_nhds hx) |>.differentiableAt (by simp))
    have hc (i : Fin d) : DifferentiableAt ℝ (fun y => C y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hC.differentiable (by simp) x)
    change ∑ i, fderiv ℝ ((fun y => D.testVelocity ψ y i) - (fun y => C y i)) x (axis i) = 0
    simp_rw [fun i => fderiv_sub (hd i) (hc i), sub_apply]
    rw [Finset.sum_sub_distrib, D.testVelocity_div ψ hz hx,hdiv,sub_self]
  · intro x hx
    have he : x ∉ ball c r := fun h => hx.2 (D.isOpen.interior_eq.symm ▸ hb h)
    change ⟪D.normal x,(D.testVelocity ψ - C) x⟫ = 0
    rw [hA he, D.testVelocity_tangent ψ hx]

theorem potential_field_at (hd : 1 < d) {B : Set (Point d)} (hB : D.IsInteriorControl B)
    {x : Point d} (hx : x ∈ D.carrier) (b : Point d) :
    ∃ A : Point d → Point d, D.IsPotential B A ∧ A x = b := by
  have hne : (B \ {x}).Nonempty := by
    by_cases hxB : x ∈ B
    · obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hB.2.1 x hxB
      exact (Potential.connected_punctured_ball hd x hr).nonempty.mono
        (sdiff_subset_sdiff_left hb)
    · obtain ⟨c,hc⟩ := hB.1
      exact ⟨c,hc,fun h => hxB ((show c = x from h) ▸ hc)⟩
  obtain ⟨c,hc⟩ := hne
  obtain ⟨r,hr,hc'⟩ := Metric.isOpen_iff.mp (hB.2.1.sdiff isClosed_singleton) c hc
  have hb : ball c r ⊆ B := hc'.trans sdiff_subset
  have hx' : x ∉ ball c r := fun h => (hc' h).2 rfl
  have hC : D.IsInteriorControl (ball c r) :=
    ⟨⟨c,mem_ball_self hr⟩,isOpen_ball,hb.trans hB.2.2⟩
  obtain ⟨ψ,hs,hz,hψ⟩ := D.runge_point hd hC hx hx' b
  obtain ⟨A,hA,he⟩ := D.corrected_potential hr hC.2.2 ψ hs hz
  refine ⟨A,⟨hA.smooth,hA.div,hA.tangent,?_⟩,
    (he hx').trans ((D.testVelocity_eq ψ hx).trans hψ)⟩
  obtain ⟨F,hF,h⟩ := hA.potential
  exact ⟨F,hF,h.mono (sdiff_subset_sdiff_right hb)⟩

end NavierStokes.Domain
