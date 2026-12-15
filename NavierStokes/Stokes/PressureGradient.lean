module

public import NavierStokes.Stokes.PressureDiv
public import NavierStokes.Potential.Neumann

/-! # Assemble the weak scalar partial derivatives into a velocity field -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Distributions

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def vectorize : D.Derivs ℝ →L[ℝ] D.Velocity :=
  ∑ i : Fin d, (((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)).compLpL 2 D.bulk) ∘L
    PiLp.proj 2 (fun _ => D.Bulk ℝ) i

theorem vectorize_ae (g : D.Derivs ℝ) :
    ∀ᵐ x ∂D.bulk, ∀ i : Fin d, D.vectorize g x i = g i x := by
  rw [vectorize,sum_apply]
  let f := fun i => ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)).compLp (g i)
  have h (i) : ⇑(f i) =ᵐ[D.bulk] fun x => g i x • axis i :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)).coeFn_compLp (g i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f,eventually_all.mpr h] with x hx he
  intro i
  change (∑ j, f j) x i = _
  rw [hx,Finset.sum_apply]
  simp [he,axis,Pi.single_apply]

theorem vectorize_distribution (g : D.Derivs ℝ) (φ : 𝓓(D.region, ℝ)) (i : Fin d) :
    (D.toDistribution (D.vectorize g) φ) i = D.toDistribution (g i) φ := by
  let a := EuclideanSpace.proj (𝕜 := ℝ) i
  change a (D.toDistribution (D.vectorize g) φ) = _
  rw [← D.testPairing_apply, ← D.testPairing_apply, D.testPairing_integral,
    D.testPairing_integral,← a.integral_comp_comm
      (ZeroBoundary.smul_integrable (D.test_memLp φ) (D.vectorize g))]
  apply integral_congr_ae
  filter_upwards [D.vectorize_ae g] with x hx
  rw [map_smul]
  exact congrArg (φ x • ·) (hx i)

theorem vectorize_h1 (g : D.Derivs ℝ) (hg : ∀ i, D.H1 (g i)) : D.H1 (D.vectorize g) := by
  choose q hq using hg
  let p (j : Fin d) : D.Derivs ℝ := WithLp.toLp 2 fun i => q i j
  refine ⟨WithLp.toLp 2 (fun j => D.vectorize (p j)),fun j => ?_⟩
  ext φ i
  change (Distribution.lineDerivCLM (axis j) (D.toDistribution (D.vectorize g)) φ) i =
    (D.toDistribution (D.vectorize (p j)) φ) i
  rw [Distribution.lineDerivCLM_apply,PiLp.neg_apply,D.vectorize_distribution,
    D.vectorize_distribution]
  change _ = D.toDistribution (q i j) φ
  rw [← hq i j,Distribution.lineDerivCLM_apply]

theorem vectorize_pair (g : D.Derivs ℝ) {φ : Point d → ℝ}
    {z : D.Jet ℝ} (hz : D.Represents z φ) :
    ⟪g,z.snd⟫ = ∫ x, ⟪gradient φ x,D.vectorize g x⟫ ∂D.bulk := by
  rw [PiLp.inner_apply]
  simp_rw [L2.inner_def]
  have hi (i : Fin d) : Integrable (fun x => ⟪g i x,z.snd i x⟫) D.bulk := by
    simp only [RCLike.inner_apply,conj_trivial]
    exact (Lp.memLp (z.snd i)).integrable_mul (Lp.memLp (g i))
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [D.vectorize_ae g,eventually_all.mpr hz.2.2] with x hx he
  rw [Gauss.decompose]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_gradient_left,hx i,he i]
  simp

theorem exists_smooth_scalar {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ v : D.ScalarH1, D.Represents v.val φ := by
  let g : D.Derivs ℝ := WithLp.toLp 2 fun i => (Gauss.derivative_memLp D hφ i).toLp _
  let z : D.Jet ℝ := WithLp.toLp 2 ((D.continuous_mem_bulk hφ.continuous).toLp _,g)
  have hz : D.Represents z φ :=
    ⟨hφ,(D.continuous_mem_bulk hφ.continuous).coeFn_toLp,
      fun i => (Gauss.derivative_memLp D hφ i).coeFn_toLp⟩
  exact ⟨⟨z,hz.hasGrad⟩,hz⟩

theorem neumann_vectorize_weak [NeZero d] (f : D.Bulk ℝ)
    {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪gradient φ x,D.vectorize (D.neumann f).val.snd x⟫ ∂D.bulk) =
      -(∫ x, φ x * D.centered f x ∂D.bulk) := by
  obtain ⟨v,hv⟩ := D.exists_smooth_scalar hφ
  rw [← D.vectorize_pair _ hv,D.neumann_weak,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hv.2.1] with x hx
  simp [hx]

end NavierStokes.Domain
