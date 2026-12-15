module

public import NavierStokes.Potential.BoundaryMap

/-! Subtract the constant interior distribution, leaving a finite-order wall functional. -/

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {f g : Point d → ℝ}

theorem interior_match (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x ∈ frontier D.carrier, f =ᶠ[𝓝 x] 0) :
    ∃ φ : 𝓓(D.region, ℝ), D.ambient f = D.ambient φ := by
  let F := D.carrier.indicator f
  have hs : tsupport F ⊆ D.carrier := by
    intro x hx
    by_contra hn
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
    by_cases hc : x ∈ closure D.carrier
    · have hw : x ∈ frontier D.carrier := ⟨hc,fun h => hn (interior_subset h)⟩
      filter_upwards [hz x hw] with y hy
      simp [F,indicator,hy]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      exact indicator_of_notMem (fun h => hy (subset_closure h)) _
  have hd : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport F
    · apply hf.contDiffAt.congr_of_eventuallyEq
      filter_upwards [D.isOpen.mem_nhds (hs hx)] with y hy
      exact indicator_of_mem hy _
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hc : HasCompactSupport F :=
    D.compact_closure.of_isClosed_subset (isClosed_tsupport _) (hs.trans subset_closure)
  let φ : 𝓓(D.region, ℝ) := ⟨F,hd,hc,hs⟩
  refine ⟨φ,Lp.ext ((D.ambient_ae hf).trans (EventuallyEq.trans ?_
    (D.ambient_ae φ.contDiff).symm))⟩
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact (indicator_of_mem hx f).symm

variable [NeZero d] {k : ℕ} (ℓ : StrongDual ℝ (D.WallJetSpace k)) (c : ℝ)

def residual (f : Point d → ℝ) := ℓ (D.wallInverse k f) - c * D.scalarMass (D.ambient f)

theorem residual_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    D.residual ℓ c (f + g) = D.residual ℓ c f + D.residual ℓ c g := by
  simp only [residual,D.wallInverse_add k hf hg,D.ambient_add hf hg,map_add]
  ring

theorem residual_smul (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    D.residual ℓ c (a • f) = a * D.residual ℓ c f := by
  simp only [residual,D.wallInverse_smul k hf,D.ambient_smul hf,map_smul,smul_eq_mul]
  ring

theorem residual_local
    (hc : ∀ φ : 𝓓(D.region, ℝ), ℓ (D.wallTest k φ) = c * ∫ y, φ y)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : ℝ)
    (he : ∀ x ∈ frontier D.carrier, f =ᶠ[𝓝 x] a • g) :
    D.residual ℓ c f = a * D.residual ℓ c g := by
  obtain ⟨φ,hφ⟩ := D.interior_match (hf.add (hg.const_smul (-a))) (by
    intro x hx
    filter_upwards [he x hx] with y hy
    simp [hy])
  change D.ambient (f + (-a) • g) = D.ambient φ at hφ
  have h : D.residual ℓ c (f + (-a) • g) = 0 := by
    unfold residual wallInverse
    rw [hφ]
    change ℓ (D.wallTest k φ) - c * D.scalarMass (D.ambient φ) = _
    rw [hc,D.ambient_test,D.testScalar_mass,sub_self]
  rw [D.residual_add ℓ c (g := (-a) • g) hf (hg.const_smul (-a)),D.residual_smul ℓ c hg,neg_mul,
    ← sub_eq_add_neg,sub_eq_zero] at h
  exact h

def residualFixed (K : Compacts (Point d)) : 𝓓_{K}(Point d, ℝ) →L[ℝ] ℝ :=
  let A : 𝓓_{K}(Point d, ℝ) →ₗ[ℝ] D.WallJetSpace k :=
    { toFun := fun φ => D.wallInverse k φ
      map_add' := fun φ ψ => D.wallInverse_add k φ.contDiff ψ.contDiff
      map_smul' := fun a φ => D.wallInverse_smul k φ.contDiff a }
  let F : 𝓓_{K}(Point d, ℝ) →L[ℝ] D.WallJetSpace k :=
    ⟨A, by
      obtain ⟨n,C,hC,h⟩ := D.wallInverse_bound k K
      exact WithSeminorms.continuous_normedSpace_rng _ (ContDiffMapSupportedIn.withSeminorms ..)
        A ⟨Finset.Iic n,⟨C,hC⟩,h⟩⟩
  ℓ ∘L F - c • (D.scalarMass ∘L High.input D K)

theorem residual_order {ρ : Point d → ℝ} (hr : HasCompactSupport ρ) :
    ∃ (q : ℕ) (L : ℝ), ∀ f : Point d → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ tsupport ρ →
      ∀ R : ℝ, 0 ≤ R → (∀ i ≤ q, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ R) →
      |D.residual ℓ c f| ≤ L * R := by
  let K : Compacts (Point d) := ⟨tsupport ρ,hr⟩
  obtain ⟨q,L,hL,h⟩ := High.test_clm_bound (D.residualFixed ℓ c K)
  refine ⟨q,L,fun f hf hs R hR hb => ?_⟩
  let φ : 𝓓_{K}(Point d, ℝ) := ⟨f,hf,fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))⟩
  have he : D.residual ℓ c f = D.residualFixed ℓ c K φ := by
    change ℓ (D.wallInverse k f) - c * D.scalarMass (D.ambient φ) = _
    rw [D.ambient_fixed]
    rfl
  rw [he,← Real.norm_eq_abs]
  refine (h φ).trans (mul_le_mul_of_nonneg_left ?_ hL)
  refine Seminorm.finset_sup_apply_le hR (fun i hi => ?_)
  exact (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ hR i φ).mpr fun x _ =>
    hb i (Finset.mem_Iic.mp hi) x

end NavierStokes.Domain
