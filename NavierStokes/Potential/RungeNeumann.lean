module

public import NavierStokes.Potential.RungePoint
public import NavierStokes.Potential.Distribution
public import NavierStokes.Potential.Regularity

/-!
# The point functional of the normalized Neumann inverse

For compactly supported tests the normalized inverse applied to the
Laplacian differs from the original test only by its mean. Consequently
its derivative at the specified interior point is the original derivative.
-/

@[expose] public section

open Set Filter MeasureTheory Topology TopologicalSpace
open scoped Distributions ContDiff

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} (D : Domain d)

theorem testScalar_add (φ ψ : 𝓓(D.region, ℝ)) :
    D.testScalar (φ + ψ) = D.testScalar φ + D.testScalar ψ := by
  apply Lp.ext
  refine (D.testScalar_ae _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [D.testScalar_ae φ, D.testScalar_ae ψ] with y hφ hψ
  simp only [add_apply, Pi.add_apply, hφ, hψ]

theorem testScalar_smul (a : ℝ) (φ : 𝓓(D.region, ℝ)) :
    D.testScalar (a • φ) = a • D.testScalar φ := by
  apply Lp.ext
  refine (D.testScalar_ae _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [D.testScalar_ae φ] with y hφ
  simp only [smul_apply, Pi.smul_apply, hφ]

theorem testScalar_mass (φ : 𝓓(D.region, ℝ)) :
    D.scalarMass (D.testScalar φ) = ∫ y, φ y := by
  rw [D.scalarMass_eq, integral_congr_ae (D.testScalar_ae φ)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => φ.zero_on_compl hy

variable [NeZero d]

def testPotential (φ : 𝓓(D.region, ℝ)) : Point d → ℝ :=
  D.highRep (D.neumann (D.testScalar φ)).val.fst

omit [NeZero d] in
theorem highRep_eventuallyEq {u : D.Bulk ℝ} {g : Point d → ℝ}
    (hg : ContinuousOn g (closure D.carrier)) (ha : ⇑u =ᵐ[D.bulk] g)
    {x : Point d} (hx : x ∈ D.carrier) :
    D.highRep u =ᶠ[𝓝 x] g := by
  have he := highRep_eq (D := D) (u := u) (f := g) isOpen_univ (hg.mono inter_subset_left)
    (ha.symm.mono fun _ h _ => h)
  exact (eventually_mem_set.mpr (D.isOpen.mem_nhds hx)).mono fun y hy =>
    he (show y ∈ closure D.carrier ∩ univ from ⟨subset_closure hy,mem_univ _⟩)

theorem testPotential_laplacian {x : Point d} (hx : x ∈ D.carrier) (φ : 𝓓(D.region, ℝ)) :
    fderiv ℝ (D.testPotential (testLaplacian φ)) x = fderiv ℝ φ x := by
  let m := D.scalarMass (D.testScalar φ) / volume.real D.carrier
  have ha : ⇑(D.neumann (D.testScalar (D.testLaplace φ))).val.fst =ᵐ[D.bulk]
      (fun y => φ y - m) := by
    rw [D.neumann_testLaplace]
    change ⇑(D.testScalar φ - m • D.scalarOne) =ᵐ[D.bulk] _
    filter_upwards [Lp.coeFn_sub (D.testScalar φ) (m • D.scalarOne), Lp.coeFn_smul m D.scalarOne,
      D.testScalar_ae φ, D.scalarOne_ae] with y hs hm hφ h₁
    simp only [hs, Pi.sub_apply, hφ, hm, Pi.smul_apply, h₁, smul_eq_mul, mul_one]
  have he := D.highRep_eventuallyEq (φ.continuous.sub continuous_const).continuousOn ha hx
  exact he.fderiv_eq.trans (fderiv_sub_const _)

theorem testPotential_smooth (φ : 𝓓(D.region, ℝ)) :
    ContDiffOn ℝ ∞ (D.testPotential φ) (closure D.carrier) ∧
      D.testPotential φ =ᵐ[D.bulk] (D.neumann (D.testScalar φ)).val.fst :=
  D.neumann_smoothOn φ.contDiff (D.testScalar_ae φ)

theorem testPotential_differentiableAt {x : Point d} (hx : x ∈ D.carrier) (φ : 𝓓(D.region, ℝ)) :
    DifferentiableAt ℝ (D.testPotential φ) x :=
  (((D.testPotential_smooth φ).1.mono subset_closure).contDiffAt
    (D.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem testPotential_add {x : Point d} (hx : x ∈ D.carrier) (φ ψ : 𝓓(D.region, ℝ)) :
    D.testPotential (φ + ψ) =ᶠ[𝓝 x] D.testPotential φ + D.testPotential ψ := by
  have hφ := (D.testPotential_smooth φ)
  have hψ := (D.testPotential_smooth ψ)
  apply D.highRep_eventuallyEq (hφ.1.continuousOn.add hψ.1.continuousOn) _ hx
  rw [D.testScalar_add, map_add]
  exact (Lp.coeFn_add _ _).trans (hφ.2.symm.add hψ.2.symm)

theorem testPotential_smul {x : Point d} (hx : x ∈ D.carrier) (a : ℝ) (φ : 𝓓(D.region, ℝ)) :
    D.testPotential (a • φ) =ᶠ[𝓝 x] a • D.testPotential φ := by
  have hφ := (D.testPotential_smooth φ)
  apply D.highRep_eventuallyEq (hφ.1.continuousOn.const_smul a) _ hx
  rw [D.testScalar_smul, map_smul]
  refine (Lp.coeFn_smul a _).trans ?_
  filter_upwards [hφ.2] with y hy
  simp only [Pi.smul_apply, hy]
  rfl

def neumannPointLM (x : Point d) (hx : x ∈ D.carrier) :
    𝓓(D.region, ℝ) →ₗ[ℝ] StrongDual ℝ (Point d) where
  toFun φ := fderiv ℝ (D.testPotential φ) x
  map_add' φ ψ := (D.testPotential_add hx φ ψ).fderiv_eq.trans
    (fderiv_add (D.testPotential_differentiableAt hx φ)
      (D.testPotential_differentiableAt hx ψ))
  map_smul' a φ := (D.testPotential_smul hx a φ).fderiv_eq.trans
    (fderiv_const_smul (D.testPotential_differentiableAt hx φ) a)

theorem runge_point_of_continuous (hd : 1 < d) {B : Set (Point d)} (hB : D.IsInteriorControl B)
    {x : Point d} (hx : x ∈ D.carrier) (hxB : x ∉ B)
    (hc : ∀ (K : Compacts (Point d)) (hK : (K : Set (Point d)) ⊆ D.region),
      Continuous (fun φ : 𝓓_{K}(Point d, ℝ) =>
        fderiv ℝ (D.testPotential (TestFunction.ofSupportedInCLM ℝ hK φ)) x))
    (b : Point d) :
    ∃ φ : 𝓓(D.region, ℝ), tsupport φ ⊆ B ∧ (∫ y, φ y) = 0 ∧
      gradient (D.testPotential φ) x = b := by
  have hL : Continuous (D.neumannPointLM x hx) :=
    (TestFunction.continuous_iff_continuous_comp _).mpr hc
  let A : 𝓓(D.region, ℝ) →L[ℝ] StrongDual ℝ (Point d) := ⟨D.neumannPointLM x hx,hL⟩
  obtain ⟨φ,hφ,hz,he⟩ := point_surjective (U := D.region) hd D.connected hx hB.2.1 hB.1
    hB.2.2 hxB A (D.testPotential_laplacian hx) (InnerProductSpace.toDual ℝ (Point d) b)
  refine ⟨φ,hφ,hz,?_⟩
  change fderiv ℝ (D.testPotential φ) x = _ at he
  rw [gradient, he, (InnerProductSpace.toDual ℝ (Point d)).symm_apply_apply]

end NavierStokes.Domain
