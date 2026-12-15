module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global continuation by bounded truncation

A time-dependent vector field on a real Hilbert space is uniformly Lipschitz
on each ball and has an upper bound on the radial component. We solve on
a whole compact interval after multiplying by a scalar cutoff, which preserves
the energy growth inequality. Grönwall places the solution inside the region
where the cutoff is one. No local solution or continuation premise is needed.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace NavierStokes.Energy.Galerkin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : ℝ} {F : ℝ → E → E}

/-- Local bounds are uniform in time and may depend on the radius. -/
structure LocalField (F : ℝ → E → E) (a b : ℝ) : Prop where
  time : ∀ x, ContinuousOn (fun t => F t x) (Icc a b)
  lipschitz : ∀ R : ℝ, 0 < R → ∃ K : ℝ≥0,
    ∀ t ∈ Icc a b, LipschitzOnWith K (F t) (closedBall 0 R)

/-- Classical solution on a closed interval, including one-sided endpoint derivatives. -/
structure Solves (F : ℝ → E → E) (a b : ℝ) (x₀ : E) (u : ℝ → E) : Prop where
  initial : u a = x₀
  deriv : ∀ t ∈ Icc a b, HasDerivWithinAt u (F t (u t)) (Icc a b) t

/-- Growth bound for the derivative of squared norm. -/
def Growth (F : ℝ → E → E) (a b A B : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ x, 2 * ⟪x, F t x⟫ ≤ A * ‖x‖ ^ 2 + B

omit [InnerProductSpace ℝ E] in
theorem LocalField.bound (h : LocalField F a b) (R : ℝ) (hR : 0 < R) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall (0 : E) R, ‖F t x‖ ≤ L := by
  obtain ⟨K, hK⟩ := h.lipschitz R hR
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.time 0)
  refine ⟨⟨K * R + |M|, by positivity⟩, fun t ht x hx => ?_⟩
  have hdist := (hK t ht).dist_le_mul x hx 0 (mem_closedBall_self hR.le)
  refine (norm_le_norm_sub_add (F t x) (F t 0)).trans
    (add_le_add ?_ ((hM t ht).trans (le_abs_self _)))
  rw [← dist_eq_norm]
  exact hdist.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg)

namespace Truncate

/-- The multiplier tapers from one to zero on a shell of width one. -/
noncomputable def weight (R : ℝ) (x : E) : ℝ := max 0 (min 1 (R + 1 - ‖x‖))

section
omit [InnerProductSpace ℝ E]
theorem weight_nonneg (R : ℝ) (x : E) : 0 ≤ weight R x := le_max_left _ _

theorem weight_le_one (R : ℝ) (x : E) : weight R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem weight_one {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : weight R x = 1 := by
  unfold weight
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem weight_zero {R : ℝ} {x : E} (hx : x ∉ closedBall (0 : E) (R + 1)) :
    weight R x = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx.le))

theorem weight_lipschitz (R : ℝ) : LipschitzWith 1 (weight (E := E) R) := by
  have h : LipschitzWith 1 (fun x : E => R + 1 - ‖x‖) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_sub_left, dist_eq_norm x y]
    exact dist_norm_norm_le x y
  exact (h.const_min 1).const_max 0

end

noncomputable def field (F : ℝ → E → E) (R t : ℝ) (x : E) : E := weight R x • F t x

theorem growth {A B : ℝ} (hg : Growth F a b A B) (hA : 0 ≤ A) (hB : 0 ≤ B) (R : ℝ) :
    Growth (field F R) a b A B := by
  intro t ht x
  rw [field, inner_smul_right, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hg t ht x) (weight_nonneg R x)).trans
    (mul_le_of_le_one_left (by positivity) (weight_le_one R x))

theorem lipschitz {K L : ℝ≥0} {R t : ℝ}
    (hK : LipschitzOnWith K (F t) (closedBall 0 (R + 1)))
    (hL : ∀ x ∈ closedBall (0 : E) (R + 1), ‖F t x‖ ≤ L) :
    LipschitzWith (K + L) (field F R t) := by
  have aux (x y : E) (hy : y ∈ closedBall (0 : E) (R + 1)) :
      dist (field F R t x) (field F R t y) ≤ ((K + L : ℝ≥0) : ℝ) * dist x y := by
    rw [NNReal.coe_add, add_mul]
    refine (dist_triangle _ (weight R x • F t y) _).trans (add_le_add ?_ ?_)
    · by_cases hx : x ∈ closedBall (0 : E) (R + 1)
      · rw [field, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (weight_nonneg _ _), ← dist_eq_norm]
        exact (mul_le_of_le_one_left dist_nonneg (weight_le_one R x)).trans
          (hK.dist_le_mul x hx y hy)
      · rw [field, weight_zero hx, zero_smul, zero_smul, dist_self]
        positivity
    · rw [field, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, mul_comm]
      exact mul_le_mul (hL y hy) ((weight_lipschitz R).dist_le_mul x y |>.trans_eq
        (by rw [NNReal.coe_one, one_mul])) dist_nonneg L.coe_nonneg
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hy : y ∈ closedBall (0 : E) (R + 1)
  · exact aux x y hy
  by_cases hx : x ∈ closedBall (0 : E) (R + 1)
  · rw [dist_comm, dist_comm x]
    exact aux y x hx
  rw [field, field, weight_zero hx, weight_zero hy, zero_smul, zero_smul, dist_self]
  positivity

end Truncate

variable {A B : ℝ} {x₀ : E} {u v : ℝ → E}

theorem Solves.continuousOn (h : Solves F a b x₀ u) : ContinuousOn u (Icc a b) :=
  fun t ht => (h.deriv t ht).continuousWithinAt

theorem Solves.right (h : Solves F a b x₀ u) (t : ℝ) (ht : t ∈ Ico a b) :
    HasDerivWithinAt u (F t (u t)) (Ici t) t :=
  (h.deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

theorem Solves.energy (h : Solves F a b x₀ u) (hg : Growth F a b A B) :
    ∀ t ∈ Icc a b, ‖u t‖ ^ 2 ≤ gronwallBound (‖x₀‖ ^ 2) A B (t - a) := by
  refine le_gronwallBound_of_liminf_deriv_right_le (f := fun t => ‖u t‖ ^ 2)
    (f' := fun t => 2 * ⟪u t, F t (u t)⟫) (h.continuousOn.norm.pow 2)
    (fun t ht _ hr => (h.right t ht).norm_sq.liminf_right_slope_le hr)
    (by rw [h.initial]) (fun t ht => hg t (Ico_subset_Icc_self ht) (u t))

theorem Solves.unique (h : Solves F a b x₀ u) (h' : Solves F a b x₀ v)
    (hf : LocalField F a b) : EqOn u v (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn h'.continuousOn
  let R := max (max M N) 1
  obtain ⟨K, hK⟩ := hf.lipschitz R (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => closedBall 0 R)
    (fun t ht => hK t (Ico_subset_Icc_self ht)) h.continuousOn h.right
    (fun t ht => mem_closedBall_zero_iff.mpr ((hM t (Ico_subset_Icc_self ht)).trans
      ((le_max_left M N).trans (le_max_left _ _)))) h'.continuousOn h'.right
    (fun t ht => mem_closedBall_zero_iff.mpr ((hN t (Ico_subset_Icc_self ht)).trans
      ((le_max_right M N).trans (le_max_left _ _)))) (h.initial.trans h'.initial.symm)

variable [CompleteSpace E]

theorem LocalField.truncated (h : LocalField F a b) (hab : a ≤ b) (x₀ : E) {R : ℝ}
    (hR : 0 < R) : ∃ u, Solves (Truncate.field F R) a b x₀ u := by
  obtain ⟨K, hK⟩ := h.lipschitz (R + 1) (by positivity)
  obtain ⟨L, hL⟩ := h.bound (R + 1) (by positivity)
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  let r : ℝ≥0 := ⟨L * (b - a), mul_nonneg L.coe_nonneg (sub_nonneg.mpr hab)⟩
  have hp : IsPicardLindelof (Truncate.field F R) t₀ x₀ r 0 L (K + L) := by
    refine ⟨fun t ht => (Truncate.lipschitz (hK t ht) (hL t ht)).lipschitzOnWith,
      fun x _ => continuousOn_const.smul (h.time x), ?_, ?_⟩
    · intro t ht x _
      by_cases hx : x ∈ closedBall (0 : E) (R + 1)
      · rw [Truncate.field, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Truncate.weight_nonneg R x)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Truncate.weight_le_one R x)).trans
          (hL t ht x hx)
      · rw [Truncate.field, Truncate.weight_zero hx, zero_smul, norm_zero]
        exact L.coe_nonneg
    · change (L : ℝ) * max (b - a) (a - a) ≤ L * (b - a) - (0 : ℝ≥0)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab), NNReal.coe_zero, sub_zero]
  obtain ⟨u, hu, hdu⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨u, hu, hdu⟩

/-- Global existence on any finite interval from the energy growth estimate. -/
theorem LocalField.solve (h : LocalField F a b) (hab : a ≤ b) (x₀ : E)
    (hg : Growth F a b A B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ u, Solves F a b x₀ u := by
  let R := Real.sqrt (gronwallBound (‖x₀‖ ^ 2) A B (b - a)) + 1
  obtain ⟨u, hu⟩ := h.truncated hab x₀ (R := R) (by unfold R; positivity)
  refine ⟨u, hu.initial, fun t ht => ?_⟩
  have hE := hu.energy (Truncate.growth hg hA hB R) t ht
  have hm := gronwallBound_mono (sq_nonneg ‖x₀‖) hB hA (sub_le_sub_right ht.2 a)
  have hR : ‖u t‖ ≤ R := (Real.le_sqrt_of_sq_le (hE.trans hm)).trans
    (le_add_of_nonneg_right zero_le_one)
  have hd := hu.deriv t ht
  rwa [Truncate.field, Truncate.weight_one hR, one_smul] at hd

end NavierStokes.Energy.Galerkin
