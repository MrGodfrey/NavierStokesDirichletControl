module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import NavierStokes.Energy.CompactTails
import Mathlib.Tactic.Positivity

/-!
# Spectral Galerkin spaces for a compact Hilbert embedding

For a compact injective real Hilbert embedding `i : V →L[ℝ] H`, cut off the spectrum
of `i* i` at `1 / (n + 1)`. Each stage keeps whole eigenspaces. No enumeration
of a basis or separability assumption is needed.
-/

@[expose] public section

open Set Filter Topology Metric Module.End
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ V] in
private theorem finite_separated {ι : Type*} {s : Set V} (hs : IsCompact s)
    (u : ι → V) (hu : ∀ a, u a ∈ s) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ a b, a ≠ b → d ≤ dist (u a) (u b)) : Finite ι := by
  obtain ⟨t, _, ht, hcov⟩ := Metric.finite_approx_of_totallyBounded hs.totallyBounded
    (d / 2) (half_pos hd)
  have approx (a : ι) : ∃ p : t, dist (u a) p.val < d / 2 := by
    obtain ⟨p, hpt, hp⟩ := Set.mem_iUnion₂.mp (hcov (hu a))
    exact ⟨⟨p, hpt⟩, mem_ball.mp hp⟩
  choose p hp using approx
  let : Finite t := ht
  apply Finite.of_injective p
  intro a b he
  by_contra hne
  have h := hp a
  rw [he] at h
  linarith only [h, hp b, hsep a b hne, dist_triangle_right (u a) (u b) (p b).val]

/-- Eigenvalues retained at a cutoff. -/
def above (T : V →L[ℝ] V) (d : ℝ) : Set ℝ :=
  {μ | d ≤ μ ∧ HasEigenvalue T.toLinearMap μ}

variable {T : V →L[ℝ] V} {d : ℝ}

/-- Images of normalized eigenvectors for distinct eigenvalues above a
positive cutoff are uniformly separated in the compact image. -/
theorem finite_above (hc : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric)
    (hd : 0 < d) : Finite (above T d) := by
  have unit (μ : above T d) : ∃ x : V, x ∈ eigenspace T.toLinearMap μ.val ∧ ‖x‖ = 1 := by
    obtain ⟨x, hx, hne⟩ := μ.property.2.exists_hasEigenvector
    refine ⟨‖x‖⁻¹ • x, (eigenspace _ _).smul_mem _ hx, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  choose v hv hv1 using unit
  obtain ⟨K, hK, hsub⟩ := hc.image_closedBall_subset_compact (f := T.toLinearMap) 1
  refine finite_separated hK (fun μ => T (v μ))
    (fun μ => hsub ⟨v μ, mem_closedBall_zero_iff.mpr (hv1 μ).le, rfl⟩) hd ?_
  intro μ ν hne
  have he (a : above T d) : T (v a) = a.val • v a := mem_eigenspace_iff.mp (hv a)
  have hmem (a : above T d) : T (v a) ∈ eigenspace T.toLinearMap a.val := by
    rw [he]
    exact (eigenspace _ _).smul_mem _ (hv a)
  have orth : ⟪T (v μ), T (v ν)⟫ = 0 :=
    hs.orthogonalFamily_eigenspaces (fun h => hne (Subtype.ext h))
      ⟨_, hmem μ⟩ ⟨_, hmem ν⟩
  have hdμ : d ≤ ‖T (v μ)‖ := by
    rw [he, norm_smul, hv1, mul_one, Real.norm_eq_abs]
    exact μ.property.1.trans (le_abs_self _)
  rw [dist_eq_norm]
  refine hdμ.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  simp only [sq, norm_sub_sq_eq_norm_sq_add_norm_sq_real orth]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- The full spectral subspace above a cutoff. -/
noncomputable def cutoff (T : V →L[ℝ] V) (d : ℝ) : Submodule ℝ V :=
  ⨆ μ : above T d, eigenspace T.toLinearMap μ.val

theorem finite_cutoff [CompleteSpace V] (hc : IsCompactOperator T)
    (hs : T.toLinearMap.IsSymmetric) (hd : 0 < d) : FiniteDimensional ℝ (cutoff T d) := by
  let := finite_above hc hs hd
  let : ∀ μ : above T d, FiniteDimensional ℝ (eigenspace T.toLinearMap μ.val) :=
    fun μ => ContinuousLinearMap.finite_dimensional_eigenspace hc μ.val
      (hd.trans_le μ.property.1).ne'
  unfold cutoff
  infer_instance

theorem cutoff_antitone (T : V →L[ℝ] V) : Antitone (cutoff T) := by
  intro a b h
  refine iSup_le fun μ => ?_
  exact le_iSup (fun ν : above T a => eigenspace T.toLinearMap ν.val)
    ⟨μ.val, h.trans μ.property.1, μ.property.2⟩

theorem eigenspace_le_cutoff {μ : ℝ} (h : d ≤ μ) :
    eigenspace T.toLinearMap μ ≤ cutoff T d := by
  intro x hx
  by_cases hx0 : x = 0
  · exact hx0.symm ▸ (cutoff T d).zero_mem
  exact (le_iSup (fun ν : above T d => eigenspace T.toLinearMap ν.val)
    ⟨μ, h, hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩⟩) hx

theorem cutoff_invariant (T : V →L[ℝ] V) (d : ℝ) :
    ∀ x ∈ cutoff T d, T x ∈ cutoff T d := by
  suffices h : cutoff T d ≤ (cutoff T d).comap T.toLinearMap from fun _ hx => h hx
  refine iSup_le fun μ x hx => ?_
  change T.toLinearMap x ∈ cutoff T d
  rw [mem_eigenspace_iff.mp hx]
  exact (cutoff T d).smul_mem _ (eigenspace_le_cutoff μ.property.1 hx)

theorem cutoff_diagonal [(cutoff T d).HasOrthogonalProjection]
    (hs : T.toLinearMap.IsSymmetric) {μ : ℝ} {x : V} (hx : x ∈ eigenspace T.toLinearMap μ) :
    (cutoff T d).starProjection x = if d ≤ μ then x else 0 := by
  split
  · exact Submodule.starProjection_eq_self_iff.mpr (eigenspace_le_cutoff ‹d ≤ μ› hx)
  · rename_i h
    rw [Submodule.starProjection_apply_eq_zero_iff, cutoff, ← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr fun ν => (Submodule.mem_orthogonal _ _).mpr fun y hy => ?_
    exact hs.orthogonalFamily_eigenspaces ((lt_of_not_ge h).trans_le ν.property.1).ne'
      ⟨y, hy⟩ ⟨x, hx⟩

/-- Cutoff eigenvalue for the Gram operator at stage `n`. -/
noncomputable def threshold (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem threshold_pos (n : ℕ) : 0 < threshold n := by
  unfold threshold
  positivity

theorem threshold_antitone : Antitone threshold := by
  intro m n h
  exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
    (add_le_add_left (Nat.cast_le.mpr h) _)

theorem exists_threshold_le {μ : ℝ} (h : 0 < μ) : ∃ n, threshold n ≤ μ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / μ)
  refine ⟨n, (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr ?_⟩
  rw [mul_comm, ← div_le_iff₀ h]
  exact hn.le.trans (le_add_of_nonneg_right zero_le_one)

variable [CompleteSpace V] [CompleteSpace H] {i : V →L[ℝ] H}

/-- The Gram operator of the embedding. -/
noncomputable def gram (i : V →L[ℝ] H) : V →L[ℝ] V :=
  (ContinuousLinearMap.adjoint i).comp i

theorem gram_compact (hc : IsCompactOperator i) : IsCompactOperator (gram i) :=
  hc.clm_comp (ContinuousLinearMap.adjoint i)

theorem gram_inner (i : V →L[ℝ] H) (x y : V) : ⟪x, gram i y⟫ = ⟪i x, i y⟫ :=
  i.adjoint_inner_right x (i y)

theorem gram_symmetric (i : V →L[ℝ] H) : (gram i).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪gram i x, y⟫ = ⟪x, gram i y⟫
  rw [gram_inner]
  exact i.adjoint_inner_left y (i x)

theorem gram_selfAdjoint (i : V →L[ℝ] H) : IsSelfAdjoint (gram i) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (gram_symmetric i)

theorem gram_pos (hi : Function.Injective i) {x : V} (hx : x ≠ 0) :
    0 < ⟪x, gram i x⟫ := by
  rw [gram_inner, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ((map_ne_zero_iff i hi).mpr hx))

theorem gram_eigenvalue_pos (hi : Function.Injective i) {μ : ℝ}
    (hμ : HasEigenvalue (gram i).toLinearMap μ) : 0 < μ := by
  obtain ⟨x, hx, hne⟩ := hμ.exists_hasEigenvector
  have h := gram_pos hi hne
  have he : gram i x = μ • x := mem_eigenspace_iff.mp hx
  rw [he, inner_smul_right, real_inner_self_eq_norm_sq] at h
  exact pos_of_mul_pos_left h (sq_nonneg _)

/-- Velocity space at stage `n` in the energy norm. -/
noncomputable def stageV (i : V →L[ℝ] H) (n : ℕ) : Submodule ℝ V :=
  cutoff (gram i) (threshold n)

/-- The same finite-dimensional space in the ambient norm. -/
noncomputable def stageH (i : V →L[ℝ] H) (n : ℕ) : Submodule ℝ H :=
  (stageV i n).map i.toLinearMap

theorem finite_stageV (hc : IsCompactOperator i) (n : ℕ) :
    FiniteDimensional ℝ (stageV i n) :=
  finite_cutoff (gram_compact hc) (gram_symmetric i) (threshold_pos n)

theorem finite_stageH (hc : IsCompactOperator i) (n : ℕ) :
    FiniteDimensional ℝ (stageH i n) := by
  let := finite_stageV hc n
  unfold stageH
  infer_instance

theorem monotone_stageV (i : V →L[ℝ] H) : Monotone (stageV i) :=
  fun _ _ h => cutoff_antitone _ (threshold_antitone h)

theorem monotone_stageH (i : V →L[ℝ] H) : Monotone (stageH i) :=
  fun _ _ h => Submodule.map_mono (monotone_stageV i h)

theorem closure_stageV (hc : IsCompactOperator i) (hi : Function.Injective i) :
    (⨆ n, stageV i n).topologicalClosure = ⊤ := by
  have hsub : (⨆ μ : ℝ, eigenspace (gram i).toLinearMap μ) ≤ ⨆ n, stageV i n := by
    refine iSup_le fun μ x hx => ?_
    by_cases hx0 : x = 0
    · subst x
      exact Submodule.zero_mem _
    obtain ⟨n, hn⟩ := exists_threshold_le (gram_eigenvalue_pos hi
      (hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩))
    exact (le_iSup (stageV i) n) (eigenspace_le_cutoff hn hx)
  rw [Submodule.topologicalClosure_eq_top_iff]
  exact bot_unique ((Submodule.orthogonal_le hsub).trans_eq
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (gram_compact hc) (gram_symmetric i)))

theorem dense_stageV (hc : IsCompactOperator i) (hi : Function.Injective i) :
    Dense (⋃ n, (stageV i n : Set V)) := by
  rw [← Submodule.coe_iSup_of_directed _ (monotone_stageV i).directed_le,
    dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, closure_stageV hc hi]
  rfl

theorem dense_stageH (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hd : DenseRange i) : Dense (⋃ n, (stageH i n : Set H)) := by
  have h := hd.dense_image i.continuous (dense_stageV hc hi)
  rw [Set.image_iUnion] at h
  exact h

variable (hc : IsCompactOperator i)

/-- Orthogonal projection in the energy Hilbert space. -/
noncomputable def projectV (n : ℕ) : V →L[ℝ] V := by
  letI := finite_stageV hc n
  exact (stageV i n).starProjection

/-- Orthogonal projection in the ambient Hilbert space. -/
noncomputable def projectH (n : ℕ) : H →L[ℝ] H := by
  letI := finite_stageH hc n
  exact (stageH i n).starProjection

theorem projectV_mem (n : ℕ) (x : V) : projectV hc n x ∈ stageV i n := by
  let := finite_stageV hc n
  exact (stageV i n).starProjection_apply_mem x

theorem projectH_mem (n : ℕ) (x : H) : projectH hc n x ∈ stageH i n := by
  let := finite_stageH hc n
  exact (stageH i n).starProjection_apply_mem x

theorem projectV_fix (n : ℕ) {x : V} (hx : x ∈ stageV i n) : projectV hc n x = x := by
  let := finite_stageV hc n
  exact Submodule.starProjection_eq_self_iff.mpr hx

theorem projectH_fix (n : ℕ) {y : H} (hy : y ∈ stageH i n) : projectH hc n y = y := by
  let := finite_stageH hc n
  exact Submodule.starProjection_eq_self_iff.mpr hy

theorem projectV_orthogonal (n : ℕ) (x : V) {y : V} (hy : y ∈ stageV i n) :
    ⟪x - projectV hc n x, y⟫ = 0 := by
  let := finite_stageV hc n
  exact Submodule.starProjection_inner_eq_zero _ _ hy

theorem projectH_orthogonal (n : ℕ) (x : H) {y : H} (hy : y ∈ stageH i n) :
    ⟪x - projectH hc n x, y⟫ = 0 := by
  let := finite_stageH hc n
  exact Submodule.starProjection_inner_eq_zero _ _ hy

theorem projectV_contraction (n : ℕ) : ‖projectV hc n‖ ≤ 1 := by
  let := finite_stageV hc n
  exact (stageV i n).starProjection_norm_le

theorem projectH_contraction (n : ℕ) : ‖projectH hc n‖ ≤ 1 := by
  let := finite_stageH hc n
  exact (stageH i n).starProjection_norm_le

/-- Orthogonality in the two norms yields exactly the same Galerkin
coefficients because the retained subspace is invariant under `i* i`. -/
theorem project_compat (n : ℕ) (x : V) : projectH hc n (i x) = i (projectV hc n x) := by
  let := finite_stageH hc n
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := stageH i n) ⟨_, projectV_mem hc n x, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  change ⟪i x - i (projectV hc n x), i y⟫ = 0
  rw [← map_sub, ← gram_inner]
  exact projectV_orthogonal hc n x (cutoff_invariant _ _ _ hy)

/-- Every eigenmode is either kept in full or discarded. -/
theorem projectV_diagonal (n : ℕ) {μ : ℝ} {x : V}
    (hx : x ∈ eigenspace (gram i).toLinearMap μ) :
    projectV hc n x = if threshold n ≤ μ then x else 0 := by
  let : FiniteDimensional ℝ (cutoff (gram i) (threshold n)) := finite_stageV hc n
  exact cutoff_diagonal (gram_symmetric i) hx

theorem projectV_tendsto (hi : Function.Injective i) (x : V) :
    Tendsto (fun n => projectV hc n x) atTop (𝓝 x) := by
  let : ∀ n, (stageV i n).HasOrthogonalProjection := fun n => by
    let := finite_stageV hc n
    infer_instance
  exact Submodule.starProjection_tendsto_self (stageV i) (monotone_stageV i) x
    (closure_stageV hc hi).ge

theorem projectH_tendsto (hi : Function.Injective i) (hd : DenseRange i) (y : H) :
    Tendsto (fun n => projectH hc n y) atTop (𝓝 y) := by
  let : ∀ n, (stageH i n).HasOrthogonalProjection := fun n => by
    let := finite_stageH hc n
    infer_instance
  refine Submodule.starProjection_tendsto_self (stageH i) (monotone_stageH i) y ?_
  intro x _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Submodule.coe_iSup_of_directed _ (monotone_stageH i).directed_le]
  exact dense_stageH hc hi hd x

/-- Operator-norm convergence on the embedded energy ball does not require
the image of the embedding to be dense in the ambient Hilbert space. -/
theorem projectH_comp_tendsto (hi : Function.Injective i) :
    Tendsto (fun n => (projectH hc n).comp i) atTop (𝓝 i) :=
  tendsto_galerkin_comp i (projectH hc)
    (hc.isCompact_closure_image_closedBall (f := i.toLinearMap) 1)
    (projectH_contraction hc) (stageV i) (monotone_stageV i) (dense_stageV hc hi)
    (fun n x hx => projectH_fix hc n ⟨x, hx, rfl⟩)

end NavierStokes.Energy.Galerkin
