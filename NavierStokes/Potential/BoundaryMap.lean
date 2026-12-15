module

public import NavierStokes.Potential.BoundaryGreen
public import NavierStokes.Potential.RungeNeumann
public import NavierStokes.Spaces.HighWallBound

/-! The boundary jet of a normalized Neumann solution as a linear map on smooth data. -/

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {f g : Point d → ℝ}

open Classical in
def ambient (f : Point d → ℝ) : D.Bulk ℝ :=
  if h : MemLp f 2 D.bulk then h.toLp f else 0

theorem ambient_ae (hf : ContDiff ℝ ∞ f) : ⇑(D.ambient f) =ᵐ[D.bulk] f := by
  have h := D.continuous_mem_bulk hf.continuous
  rw [ambient,dite_eq_left h]
  exact h.coeFn_toLp

theorem ambient_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    D.ambient (f + g) = D.ambient f + D.ambient g :=
  Lp.ext ((D.ambient_ae (hf.add hg)).trans
    (((D.ambient_ae hf).add (D.ambient_ae hg)).symm.trans (Lp.coeFn_add _ _).symm))

theorem ambient_smul (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    D.ambient (a • f) = a • D.ambient f := by
  apply Lp.ext
  refine (D.ambient_ae (hf.const_smul a)).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [D.ambient_ae hf] with x hx
  simp [hx]

theorem ambient_test (φ : 𝓓(D.region, ℝ)) : D.ambient φ = D.testScalar φ :=
  Lp.ext ((D.ambient_ae φ.contDiff).trans (D.testScalar_ae φ).symm)

theorem ambient_fixed {K : Compacts (Point d)} (φ : 𝓓_{K}(Point d, ℝ)) :
    D.ambient φ = High.input D K φ :=
  Lp.ext ((D.ambient_ae φ.contDiff).trans (High.input_ae D φ).symm)

variable [NeZero d]

def wallInverse (k : ℕ) (f : Point d → ℝ) : D.WallJetSpace k :=
  D.wallJets k (D.highRep (D.neumann (D.ambient f)).val.fst)

theorem ambient_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (D.highRep (D.neumann (D.ambient f)).val.fst) (closure D.carrier) ∧
      D.highRep (D.neumann (D.ambient f)).val.fst =ᵐ[D.bulk] (D.neumann (D.ambient f)).val.fst :=
  D.neumann_smoothOn hf (D.ambient_ae hf)

theorem wallInverse_eq (k : ℕ) (hf : ContDiff ℝ ∞ f) (hg : ContDiffOn ℝ ∞ g (closure D.carrier))
    (he : g =ᵐ[D.bulk] (D.neumann (D.ambient f)).val.fst) :
    D.wallInverse k f = D.wallJets k g := by
  have hh := highRep_eq (D := D) (u := (D.neumann (D.ambient f)).val.fst) (f := g)
    isOpen_univ (hg.continuousOn.mono inter_subset_left) (he.mono fun _ hx _ => hx)
  rw [inter_univ] at hh
  exact wallJets_congr (D.ambient_smooth hf).1 hg (hh.mono frontier_subset_closure) k

theorem wallInverse_add (k : ℕ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    D.wallInverse k (f + g) = D.wallInverse k f + D.wallInverse k g := by
  obtain ⟨sf,af⟩ := D.ambient_smooth hf
  obtain ⟨sg,ag⟩ := D.ambient_smooth hg
  refine Eq.trans (D.wallInverse_eq k (hf.add hg) (sf.add sg) ?_) (wallJets_add sf sg k)
  rw [D.ambient_add hf hg,map_add]
  exact (af.add ag).trans (Lp.coeFn_add _ _).symm

theorem wallInverse_smul (k : ℕ) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    D.wallInverse k (a • f) = a • D.wallInverse k f := by
  obtain ⟨sf,af⟩ := D.ambient_smooth hf
  refine Eq.trans (D.wallInverse_eq k (hf.const_smul a)
    ((contDiffOn_const (c := a)).smul sf) ?_) (wallJets_smul sf a k)
  rw [D.ambient_smul hf,map_smul]
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  filter_upwards [af] with x hx
  simp [hx]

def wallTestLM (k : ℕ) : 𝓓(D.region, ℝ) →ₗ[ℝ] D.WallJetSpace k where
  toFun φ := D.wallInverse k φ
  map_add' φ ψ := D.wallInverse_add k φ.contDiff ψ.contDiff
  map_smul' a φ := D.wallInverse_smul k φ.contDiff a

theorem wallInverse_bound (k : ℕ) (K : Compacts (Point d)) :
    ∃ (n : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ φ : 𝓓_{K}(Point d, ℝ),
      ‖D.wallInverse k φ‖ ≤ B * ContDiffMapSupportedIn.supSeminorm ℝ _ ℝ ⊤ K n φ := by
  obtain ⟨C,hC,h⟩ := D.wallJets_bound k
  obtain ⟨n,A,hA,ha⟩ := D.neumann_ck_bound K k
  refine ⟨n,C*A,mul_nonneg hC hA,fun φ => ?_⟩
  rw [wallInverse,D.ambient_fixed,mul_assoc]
  exact h _ (High.solution_all D φ).highRep_smoothOn.1 _
    (mul_nonneg hA (apply_nonneg _ _)) (ha φ)

def wallTest (k : ℕ) : 𝓓(D.region, ℝ) →L[ℝ] D.WallJetSpace k where
  toLinearMap := D.wallTestLM k
  cont := by
    apply (TestFunction.continuous_iff_continuous_comp _).mpr
    intro K hK
    obtain ⟨n,C,hC,h⟩ := D.wallInverse_bound k K
    let F := (D.wallTestLM k).comp (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
    exact WithSeminorms.continuous_normedSpace_rng _ (ContDiffMapSupportedIn.withSeminorms ..)
      F ⟨Finset.Iic n,⟨C,hC⟩,h⟩

theorem wallTest_apply (k : ℕ) (φ : 𝓓(D.region, ℝ)) :
    D.wallTest k φ = D.wallJets k (D.testPotential φ) := by
  change D.wallInverse k φ = _
  rw [wallInverse,D.ambient_test,testPotential]

end NavierStokes.Domain
