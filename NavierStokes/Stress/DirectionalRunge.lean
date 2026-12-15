module

public import NavierStokes.Stress.WavePotential
public import NavierStokes.Potential.BoundaryRunge

/-!
# Annihilators of directional Neumann sources

Unique continuation propagates the missing derivative globally. In the plane
only one additional degree of freedom can remain, detected by the transverse
derivative applied to a unit mass test.
-/

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} {U : Opens (Point d)}

theorem partialTest_comm (v w : Point d) (φ : 𝓓(U, ℝ)) :
    partialTest v (partialTest w φ) = partialTest w (partialTest v φ) := by
  ext x
  have h := φ.contDiff.contDiffAt (x := x)
  have hh := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  simp only [partialTest_coe]
  rw [fderiv_clm_apply hh (differentiableAt_const _),
    fderiv_clm_apply hh (differentiableAt_const _)]
  simp
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

theorem partialTest_laplacian (v : Point d) (φ : 𝓓(U, ℝ)) :
    partialTest v (testLaplacian φ) = testLaplacian (partialTest v φ) := by
  unfold testLaplacian
  rw [show ∀ f : 𝓓(U, ℝ), partialTest v f = TestFunction.lineDerivCLM ℝ v f from
    fun _ => rfl,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (partialTest_comm v (axis i) _).trans
    (congrArg (partialTest (axis i)) (partialTest_comm v (axis i) _))

theorem directional_continuation [NeZero d] (hu : IsConnected (U : Set (Point d)))
    (T : 𝓓'(U, ℝ)) (hΔ : ∀ φ, T (testLaplacian φ) = 0)
    {B : Set (Point d)} (ho : IsOpen B) (hn : B.Nonempty) (hs : B ⊆ U)
    (v : Point d) (h : ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ B → T (partialTest v φ) = 0)
    (φ : 𝓓(U, ℝ)) : T (partialTest v φ) = 0 := by
  let S : 𝓓'(U, ℝ) := T.comp (TestFunction.lineDerivCLM ℝ v)
  have hΔ' (ψ) : S (testLaplacian ψ) = 0 := by
    change T (partialTest v (testLaplacian ψ)) = 0
    rw [partialTest_laplacian,hΔ]
  have he := harmonicContinuation U hu S hΔ' ⟨B,ho,hn,hs,h⟩
  exact DFunLike.congr_fun he φ

end NavierStokes.Potential

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} {D : Domain d}

theorem distribution_zero_mean (T : 𝓓'(D.region, ℝ))
    (h : ∀ (i : Fin d) (φ), T (partialTest (axis i) φ) = 0)
    (φ : 𝓓(D.region, ℝ)) (hm : (∫ x, φ x) = 0) : T φ = 0 := by
  obtain ⟨X,hX⟩ := spatial_divergence_inverse φ hm
  have he : (∑ i, partialTest (axis i) (X i)) = φ := by
    ext x
    simp only [sum_apply,partialTest_coe,hX]
  rw [← he,map_sum,Finset.sum_eq_zero (fun i _ => h i (X i))]

theorem wave_orthogonal [NeZero d] {B : Set (Point d)} (hB : D.IsInteriorControl B)
    {k : ℕ} (ℓ : StrongDual ℝ (D.WallJetSpace k))
    (hl : ∀ c : ℝ, ℓ (D.wallJets k (fun _ => c)) = 0)
    (v : Point d)
    (hs : ∀ H : 𝓓(D.region, ℝ), tsupport H ⊆ B → ℓ (D.wallTest k (D.waveSource v H)) = 0)
    (φ : 𝓓(D.region, ℝ)) : ℓ (D.wallTest k (partialTest v φ)) = 0 := by
  apply directional_continuation (U := D.region) D.connected (ℓ.comp (D.wallTest k))
    (D.wallTest_harmonic ℓ hl) hB.2.1 hB.1 hB.2.2 v _ φ
  intro ψ hψ
  have he := hs ψ hψ
  change ℓ (D.wallTest k (-(partialTest v ψ))) = 0 at he
  rwa [map_neg,map_neg,neg_eq_zero] at he

variable {P : Domain 2}

theorem plane_transverse_constant (T : 𝓓'(P.region, ℝ))
    (hΔ : ∀ φ, T (testLaplacian φ) = 0)
    (h : ∀ φ, T (partialTest (axis 0) φ) = 0) :
    ∃ c : ℝ, ∀ φ : 𝓓(P.region, ℝ), T (partialTest (axis 1) φ) = c * ∫ x, φ x := by
  let S : 𝓓'(P.region, ℝ) := T.comp (TestFunction.lineDerivCLM ℝ (axis 1))
  have hz (i : Fin 2) (φ : 𝓓(P.region, ℝ)) : S (partialTest (axis i) φ) = 0 := by
    change T (partialTest (axis 1) (partialTest (axis i) φ)) = 0
    fin_cases i
    · rw [partialTest_comm]
      exact h _
    · have he := hΔ φ
      rwa [testLaplacian,Fin.sum_univ_two,map_add,h,zero_add] at he
  obtain ⟨c,hc⟩ := constant_on_support_of_mean_zero S (B := univ)
    (fun φ _ hm => distribution_zero_mean S hz φ hm)
  exact ⟨c,fun φ => hc φ (subset_univ _)⟩

end NavierStokes.Domain
