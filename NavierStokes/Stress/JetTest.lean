module

public import NavierStokes.Stress.HarmonicMatrix
public import NavierStokes.Stress.SmoothCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Separating the order-four partial derivatives by compact test functions

Use normalized monomials centered at the designated point. Multiplying
by a bump equal to one on a neighborhood preserves all their derivatives
at the point and makes the test compactly supported in the same patch.
-/

@[expose] public section
namespace NavierStokes.Stress.HarmonicJet
noncomputable section

open Set Topology
open scoped ContDiff
def power (x : Plane) (i : Fin 2) (n : ℕ) : Scalar :=
  fun y => (n.factorial : ℝ)⁻¹ * (y i - x i) ^ n

theorem power_smooth (x : Plane) (i : Fin 2) (n : ℕ) : ContDiff ℝ ∞ (power x i n) := by
  have h : ContDiff ℝ ∞ (fun y : Plane => y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_const.mul ((h.sub contDiff_const).pow n)

theorem power_zero (x : Plane) (i : Fin 2) : power x i 0 = fun _ => 1 := by
  funext y
  simp [power]

theorem power_center (x : Plane) (i : Fin 2) (n : ℕ) :
    power x i n x = if n = 0 then 1 else 0 := by
  cases n <;> simp [power]

theorem D_power (x : Plane) (i : Fin 2) (n : ℕ) (b : Bool) :
    D b (power x i n) =
      if n = 0 ∨ i ≠ (if b then 1 else 0) then 0 else power x i (n - 1) := by
  funext y
  cases n with
  | zero => simp [power_zero, D]
  | succ n =>
    have h := ((((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := y)).sub_const (x i)).pow
      (n + 1)).const_mul (((n + 1).factorial : ℝ)⁻¹)
    change fderiv ℝ (power x i (n+1)) y _ = _
    rw [show fderiv ℝ (power x i (n+1)) y = _ from h.fderiv]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel,
      Nat.succ_ne_zero, false_or, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    by_cases hi : i = (if b then 1 else 0)
    · simp [power, axis, EuclideanSpace.single, hi]
      field_simp
    · simp [axis, EuclideanSpace.single, hi]

def monomial (x : Plane) (p q : ℕ) : Scalar := power x 0 p * power x 1 q

theorem monomial_smooth (x : Plane) (p q : ℕ) : ContDiff ℝ ∞ (monomial x p q) :=
  (power_smooth _ _ _).mul (power_smooth _ _ _)

theorem D_monomial (x : Plane) (p q : ℕ) (b : Bool) :
    D b (monomial x p q) =
      if b then (if q = 0 then 0 else monomial x p (q - 1))
      else (if p = 0 then 0 else monomial x (p - 1) q) := by
  have h : D b (monomial x p q) =
      D b (power x 0 p) * power x 1 q + power x 0 p * D b (power x 1 q) :=
    funext fun y => D_mul isOpen_univ (power_smooth x 0 p).contDiffOn
      (power_smooth x 1 q).contDiffOn b (mem_univ y)
  rw [h, D_power, D_power]
  cases b <;> simp [monomial]

theorem iter_zero (l : List Bool) : iter l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : D i 0 = 0 := by funext x; simp [D]
    rw [iter, h, ih]

theorem iter_y (x : Plane) (p q j : ℕ) (l : List Bool) :
    iter (List.replicate j true ++ l) (monomial x p q) =
      if j ≤ q then iter l (monomial x p (q - j)) else 0 := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, iter, D_monomial]
    cases q with
    | zero => simp [iter_zero]
    | succ q => simp [ih]

theorem iter_x (x : Plane) (p q i : ℕ) :
    iter (List.replicate i false) (monomial x p q) =
      if i ≤ p then monomial x (p - i) q else 0 := by
  induction i generalizing p with
  | zero => simp [iter]
  | succ i ih =>
    rw [List.replicate_succ, iter, D_monomial]
    cases p with
    | zero => simp [iter_zero]
    | succ p => simp [ih]

theorem row_monomial (x : Plane) (r s : Row) :
    row r (monomial x s.val.1.val s.val.2.val) x = if r = s then 1 else 0 := by
  unfold row directions
  rw [iter_y]
  by_cases h : r = s
  · subst s
    rw [ite_eq_left le_rfl, iter_x, ite_eq_left le_rfl]
    simp [monomial, power_center]
  rw [ite_eq_right h]
  split
  · rw [iter_x]
    split
    · simp only [monomial, Pi.mul_apply, power_center]
      split
      · split
        · exfalso
          apply h
          exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        · exact mul_zero _
      · exact zero_mul _
    · rfl
  · rfl

variable {U K : Set Plane}

theorem point_test (ho : IsOpen U) (x : Plane) (hx : x ∈ U) (s : Row) :
    ∃ f : Scalar, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ r, row r f x = if r = s then 1 else 0 := by
  obtain ⟨T, ht, hxt, htu⟩ := exists_compact_between (isCompact_singleton (x := x))
    ho (singleton_subset_iff.mpr hx)
  obtain ⟨B, hb, _, hbu, χ, hχ, hone⟩ := Smooth.cutoff ht ho htu
  let p := monomial x s.val.1.val s.val.2.val
  have hsub : tsupport (fun y => χ.val y * p y) ⊆ B :=
    tsupport_mul_subset_left.trans hχ
  refine ⟨fun y => χ.val y * p y, (Smooth.regular χ).mul (monomial_smooth _ _ _),
    hb.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hbu, ?_⟩
  intro r
  have eq : EqOn (fun y => χ.val y * p y) p (interior T) := by
    intro y hy
    have h : χ.val y = 1 := hone y (interior_subset hy)
    exact (congrArg (· * p y) h).trans (one_mul _)
  exact (iter_congr isOpen_interior eq (directions r) (hxt (mem_singleton x))).trans
    (row_monomial x r s)

def op (u : Row → Scalar) (f : Scalar) : Scalar := fun x => ∑ i, u i x * row i f x

theorem op_nonzero (ho : IsOpen U) (u : Row → Scalar)
    (hu : ∃ i, ∃ x ∈ U, u i x ≠ 0) :
    ∃ f : Scalar, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∃ x ∈ U, op u f x ≠ 0 := by
  obtain ⟨s, x, hx, h⟩ := hu
  obtain ⟨f, hf, hc, hs, he⟩ := point_test ho x hx s
  refine ⟨f, hf, hc, hs, x, hx, ?_⟩
  simpa [op, he] using h

theorem op_smooth {u : Row → Scalar} (hu : ∀ i, ContDiff ℝ ∞ (u i))
    {f : Scalar} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (op u f) := by
  apply ContDiff.sum
  intro i _
  exact (hu i).mul (contDiffOn_univ.mp
    (iter_smooth isOpen_univ hf.contDiffOn (directions i)))

theorem op_support {u : Row → Scalar} (hk : IsClosed K) (hu : ∀ i, tsupport (u i) ⊆ K)
    (f : Scalar) : tsupport (op u f) ⊆ K := by
  apply closure_minimal _ hk
  intro x hx
  by_contra hn
  apply hx
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left
    (image_eq_zero_of_notMem_tsupport (fun h => hn (hu i h))) _

end
end NavierStokes.Stress.HarmonicJet
