module

public import NavierStokes.Stress.ExternalMoments

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith

/-!
# Uniform right inverses and positive dependencies for the external moments

For the real exterior modes at lines 3558–3583 the moment operator maps
real coefficients into the annihilator of the tangent rigid motions.
It suffices to work with a Banach target. In the two-frequency construction
of ExternalMoments, use δ/P for the perturbation parameter here.
-/

@[expose] public section

namespace NavierStokes.Stress.External

noncomputable section

variable {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype L]

variable (F E : (L → ℝ) →L[ℝ] V) (R : V →L[ℝ] (L → ℝ))

/-- The right inverse is defined everywhere, with identities asserted only
where the Neumann criterion holds. -/
def adjusted (δ : ℝ) : V →L[ℝ] (L → ℝ) :=
  R.comp (Ring.inverse (1 + δ • E.comp R))

def dependency (c : L → ℝ) (δ : ℝ) : L → ℝ :=
  c - δ • adjusted E R δ (E c)

/-- The inverse of Id + A has norm at most two if ‖A‖ ≤ 1/2.
This proof does not require V to be nontrivial. -/
theorem inverse_control [CompleteSpace V] (A : V →L[ℝ] V) (hA : ‖A‖ ≤ 1 / 2) :
    (∀ y, Ring.inverse (1 + A) y + A (Ring.inverse (1 + A) y) = y) ∧
    ‖Ring.inverse (1 + A)‖ ≤ 2 := by
  have hu : IsUnit (1 + A) := by
    rw [← sub_neg_eq_add]
    exact isUnit_one_sub_of_norm_lt_one (by rw [norm_neg]; linarith)
  have hi (y : V) : Ring.inverse (1 + A) y + A (Ring.inverse (1 + A) y) = y := by
    change ((1 + A) * Ring.inverse (1 + A)) y = y
    rw [Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  refine ⟨hi, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_⟩
  intro y
  let x := Ring.inverse (1 + A) y
  have hx : x + A x = y := hi y
  have hy : x = y - A x := eq_sub_of_add_eq hx
  have h₁ : ‖x‖ ≤ ‖y‖ + ‖A x‖ :=
    (congrArg norm hy).le.trans (norm_sub_le _ _)
  have h₂ := (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
  change ‖x‖ ≤ 2 * ‖y‖
  linarith only [h₁, h₂]

variable [CompleteSpace V]

theorem adjusted_spec (hR : ∀ x, F (R x) = x) (δ : ℝ)
    (small : ‖δ‖ * ‖E.comp R‖ ≤ 1 / 2) :
    (∀ x, (F + δ • E) (adjusted E R δ x) = x) ∧ ‖adjusted E R δ‖ ≤ 2 * ‖R‖ := by
  obtain ⟨hi, hb⟩ := inverse_control (δ • E.comp R) ((norm_smul_le _ _).trans small)
  constructor
  · intro x
    simp only [adjusted, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, hR]
    exact hi x
  · refine (R.opNorm_comp_le _).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg R)

omit [CompleteSpace V] [Fintype L] in
theorem dependency_kernel (c : L → ℝ) (hc : F c = 0) (δ : ℝ)
    (hr : ∀ x, (F + δ • E) (adjusted E R δ x) = x) :
    (F + δ • E) (dependency E R c δ) = 0 := by
  rw [dependency, map_sub, map_smul, hr, add_apply, hc,
    smul_apply, zero_add, sub_self]

omit [CompleteSpace V] in
theorem dependency_distance (c : L → ℝ) (δ : ℝ) (hb : ‖adjusted E R δ‖ ≤ 2 * ‖R‖) :
    ‖dependency E R c δ - c‖ ≤ ‖δ‖ * (2 * ‖R‖ * ‖E c‖) := by
  rw [dependency, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul]
  exact mul_le_mul_of_nonneg_left
    (((adjusted E R δ).le_opNorm (E c)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)

theorem positive_margin (c : L → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, 2 * m ≤ c i := by
  by_cases h : (Finset.univ : Finset L).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image c h
    exact ⟨c i / 2, half_pos (hc i), fun j => by
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact hi j (Finset.mem_univ _)⟩
  · exact ⟨1, zero_lt_one, fun i => (h ⟨i, Finset.mem_univ _⟩).elim⟩

/-- Increasing each denominator by adding one avoids any division by
zero even when the perturbation operator vanishes. -/
def radius (c : L → ℝ) (m : ℝ) : ℝ :=
  min ((1 / 2) / (1 + ‖E.comp R‖)) (m / (1 + 2 * ‖R‖ * ‖E c‖))

omit [CompleteSpace V] in
theorem radius_pos (c : L → ℝ) (m : ℝ) (hm : 0 < m) : 0 < radius E R c m := by
  unfold radius
  apply lt_min <;> positivity

private theorem small_product (K b δ : ℝ) (hK : 0 ≤ K) (hδ : ‖δ‖ < b / (1 + K)) :
    ‖δ‖ * K < b := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show K ≤ 1 + K by linarith)
    (norm_nonneg δ)) ?_
  exact (lt_div_iff₀ (by positivity : 0 < 1 + K)).mp hδ

/-- Uniform estimates at the explicit radius for any chosen half-margin. -/
theorem stable_at_radius (hR : ∀ x, F (R x) = x) (c : L → ℝ)
    (hc : F c = 0) (m : ℝ) (hmin : ∀ i, 2 * m ≤ c i) (δ : ℝ)
    (hδ : ‖δ‖ < radius E R c m) :
      (∀ x, (F + δ • E) (adjusted E R δ x) = x) ∧ ‖adjusted E R δ‖ ≤ 2 * ‖R‖ ∧
      (F + δ • E) (dependency E R c δ) = 0 ∧
      (∀ i, m ≤ dependency E R c δ i) ∧ ‖dependency E R c δ‖ ≤ ‖c‖ + m := by
  obtain ⟨hA, hB⟩ := lt_min_iff.mp hδ
  have h₁ := small_product _ _ δ (norm_nonneg _) hA
  have h₂ := small_product _ _ δ (by positivity) hB
  obtain ⟨hr, hb⟩ := adjusted_spec F E R hR δ h₁.le
  have hdiff := (dependency_distance E R c δ hb).trans h₂.le
  refine ⟨hr, hb, dependency_kernel F E R c hc δ hr, ?_, ?_⟩
  · intro i
    have hh' := (norm_le_pi_norm _ i).trans hdiff
    rw [Pi.sub_apply, Real.norm_eq_abs] at hh'
    linarith only [(abs_le.mp hh').1, hmin i]
  · calc
      _ = ‖dependency E R c δ - c + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖dependency E R c δ - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + m := by linarith only [hdiff]

/-- Simultaneous bounds independent of the small parameter. The same m
bounds the coordinates away from zero and controls the change in sup norm. -/
theorem stable_dependency (hR : ∀ x, F (R x) = x) (c : L → ℝ)
    (hc : F c = 0) (pos : ∀ i, 0 < c i) :
    ∃ ε m : ℝ, 0 < ε ∧ 0 < m ∧ ∀ δ : ℝ, ‖δ‖ < ε →
      (∀ x, (F + δ • E) (adjusted E R δ x) = x) ∧ ‖adjusted E R δ‖ ≤ 2 * ‖R‖ ∧
      (F + δ • E) (dependency E R c δ) = 0 ∧
      (∀ i, m ≤ dependency E R c δ i) ∧ ‖dependency E R c δ‖ ≤ ‖c‖ + m := by
  obtain ⟨m, hm, hmin⟩ := positive_margin c pos
  refine ⟨radius E R c m, m, radius_pos E R c m hm, hm, ?_⟩
  exact stable_at_radius F E R hR c hc m hmin

omit [CompleteSpace V] in
/-- Since the coefficient family is finite, surjectivity itself implies
finite dimensionality of V and hence continuity of the linear section. -/
theorem right_inverse_of_surjective (hF : Function.Surjective F) :
    ∃ S : V →L[ℝ] (L → ℝ), ∀ x, F (S x) = x := by
  let : FiniteDimensional ℝ V := FiniteDimensional.of_surjective F.toLinearMap hF
  obtain ⟨S, hS⟩ := F.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hF)
  exact ⟨S.toContinuousLinearMap, fun x => LinearMap.congr_fun hS x⟩

omit [CompleteSpace V] [Fintype L] in
/-- If the positive cone of the original modes fills the target, represent
the negative sum of all columns by nonnegative coefficients. Adding one
then produces a dependence whose entries are at least one. -/
theorem data_of_cone
    (cone : ∀ x, ∃ a : L → ℝ, (∀ i, 0 ≤ a i) ∧ F a = x) :
    Function.Surjective F ∧ ∃ c : L → ℝ, F c = 0 ∧ ∀ i, 1 ≤ c i := by
  constructor
  · intro x
    obtain ⟨a, _, ha⟩ := cone x
    exact ⟨a, ha⟩
  · obtain ⟨a, ha, he⟩ := cone (-F 1)
    refine ⟨a + 1, by rw [map_add, he, neg_add_cancel], ?_⟩
    intro i
    simp [ha i]

variable [DecidableEq L]

/-- A column of the moment operator is the moment of one real mode. -/
def column (i : L) : V := F (Pi.single i 1)

omit [CompleteSpace V] in
theorem columns_sum (a : L → ℝ) (t : ℝ) :
    (∑ l, a l • (column F l + t • column E l)) = (F + t • E) a := by
  have split : (∑ l, a l • (Pi.single l 1 : L → ℝ)) = a := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = ∑ l, (F + t • E) (a l • Pi.single l 1) := by
      simp only [map_smul, add_apply, smul_apply, column]
    _ = _ := by rw [← map_sum, split]

/-- Use a single bounded coefficient operator and a positive dependence
for all targets, with the same two frequencies at each ordered pair.
When χ=1 this gives x. For x=0 and χ=0 all amplitudes vanish. -/
theorem stable_external_moments (hR : ∀ x, F (R x) = x) (c : L → ℝ)
    (hc : F c = 0) (pos : ∀ i, 0 < c i) (P : ℕ) (h : Fintype.card (L × L) < P) :
    ∃ ε m : ℝ, 0 < ε ∧ 0 < m ∧ ∀ δ : ℝ, ‖δ‖ < ε →
      let t := δ / (P : ℝ)
      let w := dependency E R c t
      let T := adjusted E R t
      (∀ i, m ≤ w i) ∧ ‖w‖ ≤ ‖c‖ + m ∧ ‖T‖ ≤ 2 * ‖R‖ ∧
      ∀ (x : V) (χ : ℝ), ∑ k, ∑ l, ∑ b : Bool,
        splitAmplitude (label P h (k,l)) b (amplitude w (T x) χ k l) ^ 2 •
          moment (column F l) (column E l) δ (freq P (label P h (k,l)) b) =
        χ • x := by
  obtain ⟨ε, m, hε, hm, stable⟩ := stable_dependency F E R hR c hc pos
  refine ⟨ε, m, hε, hm, ?_⟩
  intro δ hδ
  let t := δ / (P : ℝ)
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have ht : ‖t‖ < ε := by
    unfold t
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (zero_le_one.trans hP)]
    exact (div_le_self (abs_nonneg _) hP).trans_lt hδ
  obtain ⟨hr, hb, hk, hw, hw'⟩ := stable t ht
  refine ⟨hw, hw', hb, ?_⟩
  intro x χ
  have hdep := (columns_sum F E (dependency E R c t) t).trans hk
  rw [external_moments P h (column F) (column E) δ _ _ (fun i => hm.trans_le (hw i)) hdep χ]
  rw [columns_sum, hr]

omit [CompleteSpace V] in
/-- The external moment construction for a spanning family with a strictly
positive dependence, with no additional inverse or completeness assumption. -/
theorem stable_of_surjective (hF : Function.Surjective F) (c : L → ℝ)
    (hc : F c = 0) (pos : ∀ i, 0 < c i) (P : ℕ) (h : Fintype.card (L × L) < P) :
    ∃ R : V →L[ℝ] (L → ℝ), (∀ x, F (R x) = x) ∧
      ∃ ε m : ℝ, 0 < ε ∧ 0 < m ∧ ∀ δ : ℝ, ‖δ‖ < ε →
      let t := δ / (P : ℝ)
      let w := dependency E R c t
      let T := adjusted E R t
      (∀ i, m ≤ w i) ∧ ‖w‖ ≤ ‖c‖ + m ∧ ‖T‖ ≤ 2 * ‖R‖ ∧
      ∀ (x : V) (χ : ℝ), ∑ k, ∑ l, ∑ b : Bool,
        splitAmplitude (label P h (k,l)) b (amplitude w (T x) χ k l) ^ 2 •
          moment (column F l) (column E l) δ (freq P (label P h (k,l)) b) =
        χ • x := by
  let : FiniteDimensional ℝ V := FiniteDimensional.of_surjective F.toLinearMap hF
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨R, hR⟩ := right_inverse_of_surjective F hF
  exact ⟨R, hR, stable_external_moments F E R hR c hc pos P h⟩

end
end NavierStokes.Stress.External
