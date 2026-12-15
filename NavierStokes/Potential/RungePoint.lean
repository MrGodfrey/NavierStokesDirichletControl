module

public import NavierStokes.Potential.RungeSupport
public import NavierStokes.Potential.RungePuncture
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pointwise Runge approximation by mean-zero interior sources

A separating functional induces a harmonic distribution on the punctured
domain. To eliminate the point-supported remainder, test only with
functions affine near the point. Their Laplacians are supported away
from it, while their first derivatives are arbitrary.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Topology TopologicalSpace
open scoped Distributions

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} {U : Opens (Point d)} {B : Set (Point d)} {x : Point d}

def testLaplacian (φ : 𝓓(U, ℝ)) : 𝓓(U, ℝ) :=
  ∑ i : Fin d, partialTest (axis i) (partialTest (axis i) φ)

theorem testLaplacian_integral (φ : 𝓓(U, ℝ)) : (∫ y, testLaplacian φ y) = 0 := by
  have he : constantDistribution U 1 (testLaplacian φ) = 0 := by
    simp only [testLaplacian, map_sum, constantDistribution_apply,
      integral_partialTest_zero, mul_zero, Finset.sum_const_zero]
  simpa only [constantDistribution_apply, one_mul] using he

theorem testLaplacian_off_point {φ : 𝓓(U, ℝ)} {b : StrongDual ℝ (Point d)}
    (h : ⇑φ =ᶠ[𝓝 x] ⇑b) : x ∉ tsupport (testLaplacian φ) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have hg (i : Fin d) : ⇑(partialTest (axis i) φ) =ᶠ[𝓝 x] fun _ => b (axis i) := by
    rw [partialTest_coe]
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [hy, b.fderiv]
  filter_upwards [eventually_all.mpr (fun i : Fin d => (hg i).fderiv (𝕜 := ℝ))] with y hy
  simp only [testLaplacian, sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [partialTest_coe (axis i) (partialTest (axis i) φ), hy i,
    fderiv_const_apply, zero_apply]

theorem affine_test (hx : x ∈ U) (b : StrongDual ℝ (Point d)) :
    ∃ φ : 𝓓(U, ℝ), fderiv ℝ φ x = b ∧ x ∉ tsupport (testLaplacian φ) := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r / 2,r,half_pos hr,half_lt_self hr⟩
  let φ : 𝓓(U, ℝ) := ⟨⇑χ * ⇑b, χ.contDiff.mul b.contDiff, χ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans (χ.tsupport_eq.le.trans hb)⟩
  have he : ⇑φ =ᶠ[𝓝 x] ⇑b := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    change χ y * b y = b y
    rw [show χ y = 1 from hy, one_mul]
  exact ⟨φ, he.fderiv_eq.trans b.fderiv, testLaplacian_off_point he⟩

def puncture (U : Opens (Point d)) (x : Point d) : Opens (Point d) :=
  ⟨(U : Set (Point d)) \ {x}, U.isOpen.sdiff isClosed_singleton⟩

theorem puncture_le (U : Opens (Point d)) (x : Point d) : puncture U x ≤ U :=
  fun _ h => h.1

theorem point_annihilator [NeZero d] (hd : 1 < d) (hU : IsConnected (U : Set (Point d)))
    (hx : x ∈ U) (ho : IsOpen B) (hn : B.Nonempty) (hs : B ⊆ U) (hxB : x ∉ B)
    (T : 𝓓'(U, ℝ)) (hB : ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ B → (∫ y, φ y) = 0 → T φ = 0)
    (hΔ : ∀ φ : 𝓓(U, ℝ), fderiv ℝ φ x = 0 → T (testLaplacian φ) = 0)
    (φ : 𝓓(U, ℝ)) (hφ : x ∉ tsupport (testLaplacian φ)) : T (testLaplacian φ) = 0 := by
  let h := puncture_le U x
  have hc : IsConnected (puncture U x : Set (Point d)) := connected_puncture hd U.isOpen hU hx
  have hs' : B ⊆ puncture U x := fun y hy => ⟨hs hy,fun he => hxB ((show y = x from he) ▸ hy)⟩
  have ha (ψ : 𝓓(puncture U x, ℝ)) :
      restrictDistribution h T (testLaplacian ψ) = 0 := by
    rw [restrictDistribution_apply]
    have he : includeTest h (testLaplacian ψ) = testLaplacian (includeTest h ψ) := by
      simp only [testLaplacian, map_sum, includeTest_partial]
    rw [he]
    apply hΔ
    rw [includeTest_coe]
    have hz : x ∉ tsupport ψ := fun h' => (ψ.tsupport_subset h').2 rfl
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq.trans (by rw [fderiv_zero]; rfl)
  obtain ⟨c,hc'⟩ := harmonicContinuation_mean_zero (puncture U x) hc
    (restrictDistribution h T) ha B ho hn hs' (fun ψ hψ hm => by
      rw [restrictDistribution_apply]
      apply hB
      · rwa [includeTest_coe]
      · rwa [includeTest_coe])
  let ψ := testLaplacian φ
  have hp : tsupport ψ ⊆ puncture U x := fun y hy =>
    ⟨ψ.tsupport_subset hy,fun he => hφ ((show y = x from he) ▸ hy)⟩
  let θ : 𝓓(puncture U x, ℝ) := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,hp⟩
  have he : includeTest h θ = ψ := TestFunction.ext fun y => congrFun (includeTest_coe h θ) y
  have hz := hc' θ
  rw [restrictDistribution_apply, he, show ⇑θ = ⇑ψ from rfl, testLaplacian_integral φ,
    mul_zero] at hz
  exact hz

/-- Interior right-hand sides of integral zero. -/
def sourceSpace (U : Opens (Point d)) (B : Set (Point d)) : Submodule ℝ 𝓓(U, ℝ) where
  carrier := {φ | tsupport φ ⊆ B ∧ constantDistribution U 1 φ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro φ ψ hφ hψ
    exact ⟨(tsupport_add φ ψ).trans (union_subset hφ.1 hψ.1),
      (map_add _ _ _).trans (by rw [hφ.2, hψ.2, add_zero])⟩
  smul_mem' := by
    intro a φ hφ
    exact ⟨(tsupport_smul_subset_right (fun _ => a) φ).trans hφ.1,
      (map_smul _ _ _).trans (by rw [hφ.2, smul_zero])⟩

theorem mem_sourceSpace (φ : 𝓓(U, ℝ)) :
    φ ∈ sourceSpace U B ↔ tsupport φ ⊆ B ∧ (∫ y, φ y) = 0 := by
  change tsupport φ ⊆ B ∧ constantDistribution U 1 φ = 0 ↔ _
  rw [constantDistribution_apply, one_mul]

/-- The range is already the whole finite-dimensional space, without taking closure. -/
theorem point_surjective [NeZero d] (hd : 1 < d) (hU : IsConnected (U : Set (Point d)))
    (hx : x ∈ U) (ho : IsOpen B) (hn : B.Nonempty) (hs : B ⊆ U) (hxB : x ∉ B)
    (A : 𝓓(U, ℝ) →L[ℝ] StrongDual ℝ (Point d))
    (hA : ∀ φ : 𝓓(U, ℝ), A (testLaplacian φ) = fderiv ℝ φ x)
    (b : StrongDual ℝ (Point d)) :
    ∃ φ : 𝓓(U, ℝ), tsupport φ ⊆ B ∧ (∫ y, φ y) = 0 ∧ A φ = b := by
  let S := (sourceSpace U B).map A.toLinearMap
  have ht : S = ⊤ := by
    by_contra hne
    obtain ⟨ℓ,hℓ,hker⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let T : 𝓓'(U, ℝ) := ℓ.toContinuousLinearMap.comp A
    have hB (φ : 𝓓(U, ℝ)) (hφ : tsupport φ ⊆ B) (hm : (∫ y, φ y) = 0) : T φ = 0 :=
      hker (show A φ ∈ S from ⟨φ,(mem_sourceSpace _).mpr ⟨hφ,hm⟩,rfl⟩)
    have hΔ (φ : 𝓓(U, ℝ)) (hφ : fderiv ℝ φ x = 0) : T (testLaplacian φ) = 0 := by
      change ℓ (A _) = 0
      rw [hA, hφ, map_zero]
    apply hℓ
    apply LinearMap.ext
    intro w
    obtain ⟨φ,hb,hφ⟩ := affine_test hx w
    have he := point_annihilator hd hU hx ho hn hs hxB T hB hΔ φ hφ
    change ℓ (A _) = 0 at he
    rw [hA, hb] at he
    exact he
  obtain ⟨φ,hφ,he⟩ := (show b ∈ S from ht.symm ▸ Submodule.mem_top)
  exact ⟨φ,((mem_sourceSpace _).mp hφ).1,((mem_sourceSpace _).mp hφ).2,he⟩

end NavierStokes.Potential
