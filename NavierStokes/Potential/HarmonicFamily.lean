module

public import NavierStokes.Potential.HarmonicTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local propagation of zeros in a family closed under differentiation
-/

@[expose] public section

open Set Filter Topology Metric

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} {J : Type*}

/-- A family of harmonic functions closed under directional derivatives.
The index `L v j` denotes the derivative in direction v of family member j. -/
structure HarmonicFamily (F : J → Point d → ℝ) (L : Point d → J → J) (R : ℝ) : Prop where
  cont : ∀ j x, ‖x‖ < 3 * R → ContinuousAt (F j) x
  deriv : ∀ j x v, ‖x‖ < 3 * R → HasDerivAt (fun t : ℝ => F j (x + t • v)) (F (L v j) x) 0
  linear : ∀ j x v, ‖x‖ < 3 * R → F (L v j) x = ∑ i, v i * F (L (axis i) j) x
  lap : ∀ j x, ‖x‖ < 3 * R → ∑ i, F (L (axis i) (L (axis i) j)) x = 0

def harmonicRadius (d : ℕ) (R : ℝ) : ℝ :=
  min R (R / ((d : ℝ) * (d + 1) * Real.exp 1))

variable {R r M : ℝ} {F : J → Point d → ℝ} {L : Point d → J → J}

theorem harmonicRadius_pos [NeZero d] (hR : 0 < R) : 0 < harmonicRadius d R := by
  have hd : 0 < d := NeZero.pos d
  unfold harmonicRadius
  positivity

namespace HarmonicFamily

variable (h : HarmonicFamily F L R)

include h

theorem along (j : J) (x v : Point d) (t : ℝ) (hx : ‖x + t • v‖ < 3 * R) :
    HasDerivAt (fun s => F j (x + s • v)) (F (L v j) (x + t • v)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add, zero_smul, add_zero, add_smul, add_assoc]
    using (h.deriv j _ v hx).tendsto_slope_zero

theorem jet (j : J) (x y : Point d) (hx : ‖x + y‖ < 3 * R) (i : Fin d) :
    TwiceAtZero (fun t => F j (x + (y + t • axis i))) (F (L (axis i) j) (x+y))
      (F (L (axis i) (L (axis i) j)) (x+y)) := by
  simp only [← add_assoc]
  refine ⟨fun t => F (L (axis i) j) (x + y + t • axis i), ?_, by simp,
    h.deriv _ _ _ hx⟩
  have he : ∀ᶠ t : ℝ in 𝓝 0, ‖x + y + t • axis i‖ < 3 * R := by
    exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa)
  filter_upwards [he] with t ht using h.along j _ _ t ht

theorem axis_bound (j : J) (x : Point d) (i : Fin d)
    (hr : 0 < r) (hM : 0 < M) (hx : ‖x‖ + r < 3 * R)
    (hb : ∀ y, ‖y‖ ≤ r → |F j (x + y)| ≤ M) :
    |F (L (axis i) j) x| ≤ (d + 1 : ℝ) * M / r := by
  have hs (y : Point d) (hy : ‖y‖ ≤ r) : ‖x + y‖ < 3 * R :=
    (norm_add_le _ _).trans_lt ((add_le_add_right hy _).trans_lt hx)
  have hc : ContinuousOn (fun y => F j (x + y)) (closedBall (0 : Point d) r) := by
    intro y hy
    have hy' : ‖y‖ ≤ r := by simpa using hy
    exact ((h.cont j _ (hs y hy')).comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
  simpa only [add_zero] using gradient_bound
    (p := fun y i => F (L (axis i) j) (x + y))
    (q := fun y i => F (L (axis i) (L (axis i) j)) (x + y))
    i hr hM hc hb (fun y hy => h.jet j x y (hs y hy)) (fun y hy => h.lap j _ (hs y hy))

theorem dir_bound (j : J) (x v : Point d)
    (hr : 0 < r) (hM : 0 < M) (hx : ‖x‖ + r < 3 * R)
    (hb : ∀ y, ‖y‖ ≤ r → |F j (x + y)| ≤ M) :
    |F (L v j) x| ≤ ((d : ℝ) * (d + 1) * ‖v‖ / r) * M := by
  rw [h.linear j x v (by linarith)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖v‖ * ((d + 1 : ℝ) * M / r)) (fun i _ => ?_)).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul (show |v i| ≤ ‖v‖ from PiLp.norm_apply_le v i)
      (h.axis_bound j x i hr hM hx hb) (abs_nonneg _) (norm_nonneg _)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

theorem iter_bound [NeZero d] (j : J) (v : Point d) (hv : v ≠ 0)
    (hR : 0 < R) (hM : 0 < M) (hb : ∀ x, ‖x‖ ≤ 2 * R → |F j x| ≤ M)
    (hr : 0 < r) (n : ℕ) (x : Point d) (hx : ‖x‖ + n * r ≤ 2 * R) :
    |F ((L v)^[n] j) x| ≤ M * ((d : ℝ) * (d + 1) * ‖v‖ / r) ^ n := by
  have hd : 0 < d := NeZero.pos d
  induction n generalizing x with
  | zero => simpa using hb x (by simpa using hx)
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc, mul_comm _ (_ / r)]
    rw [Nat.cast_succ, add_mul, one_mul] at hx
    have hp : 0 < (d : ℝ) * (d + 1) * ‖v‖ / r := by positivity
    refine h.dir_bound _ x v hr (mul_pos hM (pow_pos hp n))
      (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr.le]) ?_
    intro y hy
    exact ih _ (by linarith [norm_add_le x y])

theorem zero_at_center [NeZero d] (j : J) (v : Point d) (hR : 0 < R)
    (hv : ‖v‖ < harmonicRadius d R) (hz : ∀ n : ℕ, F ((L (-v))^[n] j) v = 0) :
    F j 0 = 0 := by
  have hd : 0 < d := NeZero.pos d
  by_cases hv' : v = 0
  · subst v
    exact hz 0
  obtain ⟨hvR,hsmall⟩ := lt_min_iff.mp hv
  let x := fun t : ℝ => v + t • (-v)
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖x t‖ ≤ R := by
    have he : x t = (1 - t) • v := by unfold x; module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans hvR.le
  have hc : ContinuousOn (F j) (closedBall (0 : Point d) (2 * R)) := by
    intro y hy
    have hy' : ‖y‖ ≤ 2 * R := by simpa using hy
    exact (h.cont _ _ (by linarith)).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  let u := fun n t => F ((L (-v))^[n] j) (x t)
  let A := (d : ℝ) * (d + 1) * ‖v‖ / R
  have hs : A * Real.exp 1 < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hsmall
    unfold A
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR, one_mul]
    linarith
  have hu : u 0 1 = 0 := by
    refine tower_zero (M := |B| + 1) ?_ ?_ (by positivity) (by unfold A; positivity) hs ?_
    · intro k t ht
      simp only [u, Function.iterate_succ_apply']
      exact h.along _ v (-v) t (show ‖x t‖ < 3 * R by linarith [hx t ht])
    · intro k
      simpa [u, x] using hz k
    · intro n hn t ht
      have hnp : 0 < (n : ℝ) := by positivity
      have hb (y : Point d) (hy : ‖y‖ ≤ 2 * R) : |F j y| ≤ |B| + 1 := by
        rw [← Real.norm_eq_abs]
        exact (hB y (by simpa using hy)).trans (by linarith [le_abs_self B])
      have he : (d : ℝ) * (d + 1) * ‖-v‖ / (R / n) = A * n := by
        rw [norm_neg]
        unfold A
        field_simp
      rw [← he]
      refine h.iter_bound j (-v) (neg_ne_zero.mpr hv') hR (by positivity) hb
        (by positivity) n (x t) ?_
      rw [mul_div_cancel₀ _ hnp.ne']
      linarith [hx t ht]
  simpa [u, x] using hu

end HarmonicFamily
end NavierStokes.Potential
