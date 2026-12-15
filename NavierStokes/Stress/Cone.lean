module

public import NavierStokes.Stress.Perturbation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite real waves generating the moment space

The finite selection in the proof of lem:scalarcone (lines 3120–3129).
The index type can carry the full potential or any other witness needed
by the caller. The finite selection retains those indices. Adjoining
zero to the convex hull also handles the zero-dimensional moment space
and a possibly empty family without assuming that a wave exists there.
-/

@[expose] public section

namespace NavierStokes.Stress.External

noncomputable section

open Set Metric

variable {V ι L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype L]

/-- Select finitely many wave indices and a strict uniform negative margin
on the unit sphere of the dual. No topology on the wave indices is needed. -/
theorem select_waves [FiniteDimensional ℝ V] (w : ι → V)
    (neg : ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∃ i, f (w i) < 0) :
    ∃ (s : Finset ι) (ε : ℝ), 0 < ε ∧
      ∀ f : V →L[ℝ] ℝ, ‖f‖ = 1 → ∃ i ∈ s, f (w i) < -ε := by
  classical
  let J := ι × {r : ℝ // 0 < r}
  let U := fun j : J => {f : V →L[ℝ] ℝ | f (w j.1) < -j.2.val}
  have ho (j : J) : IsOpen (U j) :=
    isOpen_lt ((ContinuousLinearMap.apply ℝ ℝ) (w j.1)).continuous continuous_const
  have cover : sphere (0 : V →L[ℝ] ℝ) 1 ⊆ ⋃ j, U j := by
    intro f hf
    have hne : f ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hf]; exact zero_lt_one)
    obtain ⟨i, hi⟩ := neg f hne
    exact mem_iUnion.mpr ⟨(i, ⟨-f (w i) / 2, by linarith⟩),
      show f (w i) < -(-f (w i) / 2) by linarith⟩
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : V →L[ℝ] ℝ) 1).elim_finite_subcover U ho cover
  obtain ⟨ε, hε, margin⟩ := positive_margin (fun j : ↥t => j.val.2.val)
    (fun j => j.val.2.property)
  refine ⟨t.image Prod.fst, ε, hε, ?_⟩
  intro f hf
  obtain ⟨j, hj, hfj⟩ := mem_iUnion₂.mp (ht (mem_sphere_zero_iff_norm.mpr hf))
  refine ⟨j.1, Finset.mem_image_of_mem _ hj, ?_⟩
  change f (w j.1) < -j.2.val at hfj
  have hm : 2 * ε ≤ j.2.val := margin ⟨j, hj⟩
  linarith

/-- Separating a point of the closed ε-ball from this compact convex hull
would contradict the uniform negative margin for the normalized separator. -/
theorem ball_in_hull (w : L → V) (ε : ℝ)
    (neg : ∀ f : V →L[ℝ] ℝ, ‖f‖ = 1 → ∃ i, f (w i) < -ε) :
    closedBall (0 : V) ε ⊆ convexHull ℝ (insert 0 (range w)) := by
  intro x hx
  by_contra hn
  obtain ⟨f, b, hxb, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (((finite_range w).insert 0).isClosed_convexHull ℝ) hn
  have hx0 : f x < 0 := by
    have hz := hsep 0 (subset_convexHull ℝ _ (mem_insert _ _))
    simpa using hxb.trans hz
  have hf : f ≠ 0 := by
    intro h
    rw [h] at hx0
    exact lt_irrefl _ hx0
  let g := ‖f‖⁻¹ • f
  have hg : ‖g‖ = 1 := by
    rw [show g = ‖f‖⁻¹ • f by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
  obtain ⟨i, hi⟩ := neg g hg
  have hs := hxb.trans (hsep (w i) (subset_convexHull ℝ _
    (mem_insert_of_mem _ (mem_range_self i))))
  have hlt : g x < g (w i) :=
    mul_lt_mul_of_pos_left hs (inv_pos.mpr (norm_pos_iff.mpr hf))
  have bound := g.le_opNorm x
  rw [Real.norm_eq_abs, hg, one_mul] at bound
  exact (not_lt_of_ge (abs_le.mp (bound.trans (mem_closedBall_zero_iff.mp hx))).1)
    (hlt.trans hi)

/-- Continuous linear synthesis of the selected moment vectors. -/
def synthesis (w : L → V) : (L → ℝ) →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.proj i : (L → ℝ) →L[ℝ] ℝ).smulRight (w i)

theorem synthesis_apply (w : L → V) (a : L → ℝ) :
    synthesis w a = ∑ i, a i • w i := by
  simp [synthesis]

theorem synthesis_column [DecidableEq L] (w : L → V) (i : L) :
    column (synthesis w) i = w i := by
  simp [column, synthesis_apply, Pi.single_apply, ite_smul]

theorem hull_in_cone (w : L → V) :
    convexHull ℝ (insert 0 (range w)) ⊆ (synthesis w) '' Ici (0 : L → ℝ) := by
  classical
  apply convexHull_min _ ((convex_Ici _).linear_image (synthesis w).toLinearMap)
  rintro y (rfl | ⟨i, rfl⟩)
  · exact ⟨0, by simp, map_zero _⟩
  · refine ⟨Pi.single i 1, ?_, synthesis_column w i⟩
    intro j
    simp [Pi.single_apply]
    split <;> norm_num

theorem cone_of_margin (w : L → V) (ε : ℝ) (hε : 0 < ε)
    (neg : ∀ f : V →L[ℝ] ℝ, ‖f‖ = 1 → ∃ i, f (w i) < -ε)
    (x : V) : ∃ a : L → ℝ, (∀ i, 0 ≤ a i) ∧ synthesis w a = x := by
  let r := ε / (1 + ‖x‖)
  have hr : 0 < r := by unfold r; positivity
  have hx : r • x ∈ closedBall (0 : V) ε := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc
      _ ≤ r * (1 + ‖x‖) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = ε := div_mul_cancel₀ _ (by positivity : (1 + ‖x‖) ≠ 0)
  obtain ⟨a, ha, he⟩ := hull_in_cone w (ball_in_hull w ε neg hx)
  refine ⟨r⁻¹ • a, fun i => mul_nonneg (inv_nonneg.mpr hr.le) (ha i), ?_⟩
  rw [map_smul, he, inv_smul_smul₀ hr.ne']

/-- The selected waves generate every moment with nonnegative coefficients.
Both the family and the margin are fixed before any target is specified. -/
theorem finite_wave_cone [FiniteDimensional ℝ V] (w : ι → V)
    (neg : ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∃ i, f (w i) < 0) :
    ∃ s : Finset ι, ∀ x : V, ∃ a : ↥s → ℝ, (∀ i, 0 ≤ a i) ∧
      synthesis (fun i : ↥s => w i.val) a = x := by
  obtain ⟨s, ε, hε, hs⟩ := select_waves w neg
  refine ⟨s, cone_of_margin _ ε hε ?_⟩
  intro f hf
  obtain ⟨i, hi, h⟩ := hs f hf
  exact ⟨⟨i, hi⟩, h⟩

/-- Full cone, continuous linear section, and dependence with coefficients
at least one, all witnessed on the very same finite subfamily. -/
theorem finite_wave_data [FiniteDimensional ℝ V] (w : ι → V)
    (neg : ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∃ i, f (w i) < 0) :
    ∃ s : Finset ι,
      let F := synthesis (fun i : ↥s => w i.val)
      (∀ x : V, ∃ a : ↥s → ℝ, (∀ i, 0 ≤ a i) ∧ F a = x) ∧
      (∃ R : V →L[ℝ] (↥s → ℝ), ∀ x, F (R x) = x) ∧
      (∃ c : ↥s → ℝ, F c = 0 ∧ ∀ i, 1 ≤ c i) := by
  obtain ⟨s, hs⟩ := finite_wave_cone w neg
  obtain ⟨surj, dep⟩ := data_of_cone _ hs
  exact ⟨s, hs, right_inverse_of_surjective _ surj, dep⟩

/-- Every functional on a subspace of the moment space is evaluation
against a rigid motion. First extend it linearly, then use finite-dimensional
reflexivity after identifying continuous and algebraic duals. -/
theorem dual_evaluation [FiniteDimensional ℝ V] (W : Submodule ℝ (V →L[ℝ] ℝ))
    (f : W →L[ℝ] ℝ) : ∃ x : V, ∀ m : W, m.val x = f m := by
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_extend
  let d : Module.Dual ℝ (Module.Dual ℝ V) :=
    g.comp (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).toLinearMap
  refine ⟨(Module.evalEquiv ℝ V).symm d, ?_⟩
  intro m
  exact (Module.apply_evalEquiv_symm_apply ℝ V m.val.toLinearMap d).trans
    (LinearMap.congr_fun hg m)

/-- In the paper W is the annihilator of the tangent rigid motions K₀.
To test signs on W it suffices to consider rigid motions outside K₀. -/
theorem dual_sign_of_evaluation [FiniteDimensional ℝ V] (W : Submodule ℝ (V →L[ℝ] ℝ))
    (K₀ : Set V) (vanish : ∀ m : W, ∀ x ∈ K₀, m.val x = 0) (w : ι → W)
    (neg : ∀ x ∉ K₀, ∃ i, (w i).val x < 0)
    (f : W →L[ℝ] ℝ) (hf : f ≠ 0) : ∃ i, f (w i) < 0 := by
  obtain ⟨x, hx⟩ := dual_evaluation W f
  have hn : x ∉ K₀ := by
    intro h
    exact hf (ContinuousLinearMap.ext fun m => (hx m).symm.trans (vanish m x h))
  obtain ⟨i, hi⟩ := neg x hn
  exact ⟨i, (hx (w i)) ▸ hi⟩

theorem finite_moment_data [FiniteDimensional ℝ V] (W : Submodule ℝ (V →L[ℝ] ℝ))
    (K₀ : Set V) (vanish : ∀ m : W, ∀ x ∈ K₀, m.val x = 0) (w : ι → W)
    (neg : ∀ x ∉ K₀, ∃ i, (w i).val x < 0) :
    ∃ s : Finset ι,
      let F := synthesis (fun i : ↥s => w i.val)
      (∀ x : W, ∃ a : ↥s → ℝ, (∀ i, 0 ≤ a i) ∧ F a = x) ∧
      (∃ R : W →L[ℝ] (↥s → ℝ), ∀ x, F (R x) = x) ∧
      (∃ c : ↥s → ℝ, F c = 0 ∧ ∀ i, 1 ≤ c i) :=
  finite_wave_data w (dual_sign_of_evaluation W K₀ vanish w neg)

end
end NavierStokes.Stress.External
