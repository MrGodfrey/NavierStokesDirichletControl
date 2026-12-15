module

public import NavierStokes.Potential.BoundarySupport

/-!
# Boundary Runge duality

The annihilator of constants and controlled Neumann potentials vanishes
on every smooth ambient trace. The harmonic continuation argument takes
place inside the domain before eliminating the wall contribution.
-/

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} [NeZero d] (D : Domain d) {k : ℕ} (ℓ : StrongDual ℝ (D.WallJetSpace k))
  (hl : ∀ c : ℝ, ℓ (D.wallJets k (fun _ => c)) = 0)

include hl

theorem residual_lap (c : ℝ) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw : ∀ x ∈ frontier D.carrier, fderiv ℝ f x (D.normal x) = 0) :
    D.residual ℓ c (Potential.lap f) = ℓ (D.wallJets k f) := by
  obtain ⟨hm,m,he⟩ := D.neumann_ambient hf hw (D.ambient_ae (lap_smooth hf))
  have hs := (D.ambient_smooth (lap_smooth hf)).1
  let a := fun _ : Point d => -m
  have ha : ContDiffOn ℝ ∞ a (closure D.carrier) := contDiffOn_const
  have h : D.wallInverse k (Potential.lap f) = D.wallJets k f + D.wallJets k a := by
    rw [← wallJets_add hf.contDiffOn ha]
    refine wallJets_congr hs (hf.contDiffOn.add ha) ?_ k
    intro x hx
    exact (he (frontier_subset_closure hx)).trans (sub_eq_add_neg _ _)
  rw [residual,h,map_add,hm,mul_zero,sub_zero,show ℓ (D.wallJets k a) = 0 from hl _,add_zero]

theorem wallTest_harmonic (φ : 𝓓(D.region, ℝ)) :
    ℓ (D.wallTest k (testLaplacian φ)) = 0 := by
  have he : ⇑(testLaplacian φ) = Potential.lap φ := by
    funext x
    simp only [testLaplacian,sum_apply,partialTest_coe,Potential.lap,dir]
    rfl
  have hz (x) (hx : x ∈ frontier D.carrier) : ⇑φ =ᶠ[𝓝 x] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    exact fun h => hx.2 (D.isOpen.interior_eq.symm ▸ φ.tsupport_subset h)
  have hw (x) (hx : x ∈ frontier D.carrier) : fderiv ℝ φ x (D.normal x) = 0 := by
    rw [(hz x hx).fderiv_eq]
    simp
  have hv := D.residual_lap ℓ hl 0 φ.contDiff hw
  rw [residual,zero_mul,sub_zero,wallJets_eq_zero φ.contDiff.contDiffOn
    (fun x hx => (hz x hx).self_of_nhds),map_zero] at hv
  change ℓ (D.wallInverse k (testLaplacian φ)) = 0
  rw [he,hv]

theorem wall_annihilator {B : Set (Point d)} (hB : D.IsInteriorControl B)
    (hs : ∀ φ : 𝓓(D.region, ℝ), tsupport φ ⊆ B → (∫ x, φ x) = 0 → ℓ (D.wallTest k φ) = 0)
    {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) : ℓ (D.wallJets k g) = 0 := by
  let T : 𝓓'(D.region, ℝ) := ℓ.comp (D.wallTest k)
  obtain ⟨c,hc⟩ := harmonicContinuation_mean_zero D.region D.connected T
    (D.wallTest_harmonic ℓ hl) B hB.2.1 hB.1 hB.2.2 hs
  obtain ⟨ρ,hr,hcr,hw⟩ := D.radius_exists
  obtain ⟨q,L,hb⟩ := D.residual_order ℓ c hcr
  obtain ⟨f,hf,he,hn⟩ := wall_neumann_extension D hg
  rw [← wallJets_congr hf.contDiffOn hg.contDiffOn he,← D.residual_lap ℓ hl c hf hn]
  refine boundary_descent D (D.residual ℓ c) hr hcr hw
    (fun _ _ ha hb' => D.residual_add ℓ c ha hb')
    (fun _ _ ha hb' => D.residual_local ℓ c hc ha hb') hb ?_ _ (lap_smooth hf)
  intro u hu hz
  rw [D.residual_lap ℓ hl c hu (fun x hx => (hz x hx).2),
    wallJets_eq_zero hu.contDiffOn (fun x hx => (hz x hx).1),map_zero]

end NavierStokes.Domain
