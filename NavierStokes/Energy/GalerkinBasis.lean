module

public import NavierStokes.Energy.Galerkin

/-!
# Physical Galerkin modes

Diagonalize the energy product in the ambient scalar product on each
spectral stage. The test identity holds for arbitrary energy vectors.
-/

@[expose] public section

open Filter Topology Module.End
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {i : V →L[ℝ] H}

/-- Mode indices of a stage. The empty stage is allowed. -/
abbrev Index (i : V →L[ℝ] H) (n : ℕ) := Fin (Module.finrank ℝ (stageH i n))

/-- The mass basis and its energy-space representatives. -/
structure Modes (i : V →L[ℝ] H) (n : ℕ) where
  basis : OrthonormalBasis (Index i n) ℝ (stageH i n)
  velocity : Index i n → V
  mem : ∀ j, velocity j ∈ stageV i n
  image : ∀ j, i (velocity j) = basis j
  stiffness : Index i n → ℝ
  test : ∀ j x, ⟪x, velocity j⟫ = stiffness j * ⟪i x, i (velocity j)⟫

noncomputable def stageEquiv (hi : Function.Injective i) (n : ℕ) :
    stageV i n ≃ₗ[ℝ] stageH i n :=
  LinearEquiv.ofBijective
    ((i.toLinearMap.domRestrict (stageV i n)).codRestrict (stageH i n)
      (fun x => ⟨x.val, x.property, rfl⟩))
    ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)), by
      rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩⟩

/-- The construction diagonalizes the Gram operator of the inverse
embedding on the finite stage. Projection compatibility extends the
resulting finite-dimensional identity to every `x : V`. -/
noncomputable def modes (hc : IsCompactOperator i) (hi : Function.Injective i) (n : ℕ) :
    Modes i n := by
  letI := finite_stageH hc n
  let e := stageEquiv hi n
  let J : stageH i n →L[ℝ] V :=
    (stageV i n).subtypeL.comp e.symm.toLinearMap.toContinuousLinearMap
  have hJ (y : stageH i n) : i (J y) = y := congrArg Subtype.val (e.apply_symm_apply y)
  have hmem (y : stageH i n) : J y ∈ stageV i n := (e.symm y).property
  let hs := gram_symmetric J
  let b := hs.eigenvectorBasis rfl
  let a := hs.eigenvalues rfl
  refine ⟨b, fun j => J (b j), fun j => hmem _, fun j => hJ _, a, ?_⟩
  intro j x
  have h₁ := projectV_orthogonal hc n x (hmem (b j))
  have h₂ := projectH_orthogonal hc n (i x) (b j).property
  rw [inner_sub_left, sub_eq_zero] at h₁ h₂
  let z : stageH i n := ⟨projectH hc n (i x), projectH_mem hc n (i x)⟩
  have hz : J z = projectV hc n x := hi ((hJ z).trans (project_compat hc n x))
  have hev : gram J (b j) = a j • b j := hs.apply_eigenvectorBasis rfl j
  change ⟪x, J (b j)⟫ = a j * ⟪i x, i (J (b j))⟫
  rw [h₁, hJ, h₂, ← hz, ← gram_inner J, hev, inner_smul_right]
  rfl

namespace Modes

variable {n : ℕ} (m : Modes i n)

theorem mass (j k : Index i n) :
    ⟪i (m.velocity j), i (m.velocity k)⟫ = if j = k then 1 else 0 := by
  rw [m.image, m.image]
  exact orthonormal_iff_ite.mp m.basis.orthonormal j k

theorem energy (j k : Index i n) :
    ⟪m.velocity j, m.velocity k⟫ = if j = k then m.stiffness j else 0 := by
  rw [m.test, m.mass]
  split
  · subst k
    exact mul_one _
  · exact mul_zero _

theorem velocity_ne_zero (j : Index i n) : m.velocity j ≠ 0 := by
  intro h
  have he := m.mass j j
  simp [h] at he

theorem stiffness_pos (j : Index i n) : 0 < m.stiffness j := by
  have he := m.energy j j
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at he
  exact he ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (m.velocity_ne_zero j))

theorem gram_eigenmode (j : Index i n) :
    m.velocity j ∈ eigenspace (gram i).toLinearMap (1 / m.stiffness j) := by
  rw [mem_eigenspace_iff]
  refine ext_inner_left ℝ fun x => ?_
  change ⟪x, gram i (m.velocity j)⟫ = ⟪x, (1 / m.stiffness j) • m.velocity j⟫
  rw [gram_inner, inner_smul_right, m.test, ← mul_assoc, one_div,
    inv_mul_cancel₀ (m.stiffness_pos j).ne', one_mul]

theorem stiffness_le (hc : IsCompactOperator i) (j : Index i n) :
    m.stiffness j ≤ (n : ℝ) + 1 := by
  have h := projectV_diagonal hc n (m.gram_eigenmode j)
  rw [projectV_fix hc n (m.mem j)] at h
  by_contra hlt
  have hgt : 1 / m.stiffness j < threshold n :=
    one_div_lt_one_div_of_lt (by positivity) (lt_of_not_ge hlt)
  rw [ite_eq_right (not_le_of_gt hgt)] at h
  exact m.velocity_ne_zero j h

/-- Fourier coefficients use the ambient scalar product throughout. -/
noncomputable def coeff (y : H) (j : Index i n) : ℝ := ⟪y, i (m.velocity j)⟫

theorem coeff_projectH (hc : IsCompactOperator i) (y : H) (j : Index i n) :
    m.coeff (projectH hc n y) j = m.coeff y j := by
  have h := projectH_orthogonal hc n y (m.basis j).property
  rw [inner_sub_left, sub_eq_zero] at h
  unfold coeff
  rw [m.image, h]

theorem coeff_projectV (hc : IsCompactOperator i) (x : V) (j : Index i n) :
    m.coeff (i (projectV hc n x)) j = m.coeff (i x) j := by
  rw [← project_compat, m.coeff_projectH]

theorem projectH_sum (hc : IsCompactOperator i) (y : H) :
    projectH hc n y = ∑ j, m.coeff y j • i (m.velocity j) := by
  let z : stageH i n := ⟨projectH hc n y, projectH_mem hc n y⟩
  have h := congrArg (stageH i n).subtype (m.basis.sum_repr' z)
  rw [map_sum] at h
  refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, ← m.coeff_projectH hc y, coeff, m.image, real_inner_comm]
  rfl

theorem projectV_sum (hc : IsCompactOperator i) (hi : Function.Injective i) (x : V) :
    projectV hc n x = ∑ j, m.coeff (i x) j • m.velocity j := by
  apply hi
  simp only [← project_compat, m.projectH_sum hc, map_sum, map_smul]

theorem mass_sum (hc : IsCompactOperator i) (y : H) :
    ‖projectH hc n y‖ ^ 2 = ∑ j, (m.coeff y j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [m.projectH_sum hc]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, sq, ← m.coeff_projectH hc y j]
  rfl

theorem energy_sum (hc : IsCompactOperator i) (hi : Function.Injective i) (x : V) :
    ‖projectV hc n x‖ ^ 2 = ∑ j, m.stiffness j * (m.coeff (i x) j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [m.projectV_sum hc hi]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, m.test, sq, mul_left_comm, ← m.coeff_projectV hc x j]
  rfl

theorem coeff_tail_zero (hc : IsCompactOperator i) (k : ℕ) (x : V) (j : Index i n)
    (hj : m.stiffness j ≤ (k : ℝ) + 1) :
    m.coeff (i (x - projectV hc k x)) j = 0 := by
  have hmem : m.velocity j ∈ stageV i k :=
    eigenspace_le_cutoff (one_div_le_one_div_of_le (m.stiffness_pos j) hj) (m.gram_eigenmode j)
  rw [coeff, map_sub, ← project_compat]
  exact projectH_orthogonal hc k (i x) ⟨_, hmem, rfl⟩

end Modes

/-- The retained modes have bounded stiffness, giving the inverse estimate. -/
theorem inverse_estimate (hc : IsCompactOperator i) (hi : Function.Injective i)
    (n : ℕ) (x : V) : ‖projectV hc n x‖ ^ 2 ≤ ((n : ℝ) + 1) * ‖projectH hc n (i x)‖ ^ 2 := by
  let m := modes hc hi n
  rw [m.energy_sum hc hi, m.mass_sum hc, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (m.stiffness_le hc j) (sq_nonneg _)

theorem energy_tail_le (hc : IsCompactOperator i) (n : ℕ) (x : V) :
    ‖x - projectV hc n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (projectV_orthogonal hc n x (projectV_mem hc n x))
  rw [sub_add_cancel] at h
  rw [sq, sq, h]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- Quantitative truncation error from the exact threshold:
`‖i x - Pₙ (i x)‖² ≤ ‖x‖² / (n+1)`. No unspecified embedding constant enters. -/
theorem ambient_tail_le (hc : IsCompactOperator i) (hi : Function.Injective i)
    (n : ℕ) (x : V) : ‖i x - projectH hc n (i x)‖ ^ 2 ≤ ‖x‖ ^ 2 / ((n : ℝ) + 1) := by
  let w := x - projectV hc n x
  have hlim := (i.continuous.tendsto w).comp (projectV_tendsto hc hi w)
  have hbound (k : ℕ) :
      ((n : ℝ) + 1) * ‖i (projectV hc k w)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    let m := modes hc hi k
    have hproj : ‖projectV hc k w‖ ≤ ‖w‖ := by
      let := finite_stageV hc k
      exact (stageV i k).norm_starProjection_apply_le w
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hproj 2)
    rw [← project_compat, m.mass_sum hc, m.energy_sum hc hi, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_total ((n : ℝ) + 1) (m.stiffness j) with hj | hj
    · exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    · have hz : m.coeff (i w) j = 0 := m.coeff_tail_zero hc n x j hj
      simp [hz]
  rw [project_compat, ← map_sub, le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1), mul_comm]
  exact (le_of_tendsto ((hlim.norm.pow 2).const_mul ((n : ℝ) + 1))
    (Eventually.of_forall hbound)).trans (energy_tail_le hc n x)

/-- Finite-rank lifting of arbitrary ambient data into the energy space. -/
noncomputable def projectHV (hc : IsCompactOperator i) (hi : Function.Injective i) (n : ℕ) :
    H →L[ℝ] V := by
  letI := finite_stageH hc n
  exact (stageV i n).subtypeL.comp
    ((stageEquiv hi n).symm.toLinearMap.toContinuousLinearMap.comp
      (stageH i n).orthogonalProjectionOnto)

variable (hc : IsCompactOperator i) (hi : Function.Injective i)

theorem projectHV_image (n : ℕ) (y : H) :
    i (projectHV hc hi n y) = projectH hc n y := by
  let := finite_stageH hc n
  exact congrArg Subtype.val ((stageEquiv hi n).apply_symm_apply
    ((stageH i n).orthogonalProjectionOnto y))

theorem projectHV_embed (n : ℕ) (x : V) :
    projectHV hc hi n (i x) = projectV hc n x :=
  hi ((projectHV_image hc hi n (i x)).trans (project_compat hc n x))

theorem projectHV_mem (n : ℕ) (y : H) : projectHV hc hi n y ∈ stageV i n := by
  let := finite_stageH hc n
  exact ((stageEquiv hi n).symm ((stageH i n).orthogonalProjectionOnto y)).property

theorem projectHV_estimate (n : ℕ) (y : H) :
    ‖projectHV hc hi n y‖ ^ 2 ≤ ((n : ℝ) + 1) * ‖y‖ ^ 2 := by
  have h := inverse_estimate hc hi n (projectHV hc hi n y)
  rw [projectV_fix hc n (projectHV_mem hc hi n y), projectHV_image,
    projectH_fix hc n (projectH_mem hc n y)] at h
  let := finite_stageH hc n
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((stageH i n).norm_starProjection_apply_le y) 2) (by positivity))

/-- Finite-dimensional stiffness operator extended by zero on the ambient
orthogonal complement. -/
noncomputable def stiffnessH (n : ℕ) : H →L[ℝ] H :=
  gram (projectHV hc hi n)

theorem stiffnessH_test (n : ℕ) (y : H) {x : V} (hx : x ∈ stageV i n) :
    ⟪i x, stiffnessH hc hi n y⟫ = ⟪x, projectHV hc hi n y⟫ := by
  rw [stiffnessH, gram_inner, projectHV_embed, projectV_fix hc n hx]

theorem Modes.stiffnessH_eigenmode {n : ℕ} (m : Modes i n) (j : Index i n) :
    stiffnessH hc hi n (i (m.velocity j)) = m.stiffness j • i (m.velocity j) := by
  refine ext_inner_left ℝ fun y => ?_
  have h := projectH_orthogonal hc n y (y := i (m.velocity j)) ⟨_, m.mem j, rfl⟩
  rw [inner_sub_left, sub_eq_zero] at h
  rw [stiffnessH, gram_inner, projectHV_embed, projectV_fix hc n (m.mem j),
    m.test, projectHV_image, ← h, inner_smul_right]

end NavierStokes.Energy.Galerkin
