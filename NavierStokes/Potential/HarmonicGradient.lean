module

public import NavierStokes.Potential.HarmonicReflection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The interior gradient estimate

Apply the strict maximum principle to the odd part of the harmonic
function minus the comparison polynomial, then differentiate from
the right at the origin.
-/

@[expose] public section

open Set Filter Topology Metric

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} {r M : ℝ} {f : Point d → ℝ} {p q : Point d → Fin d → ℝ}

def comparison (i : Fin d) (r C : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  f x - f (mirror i x) - C * barrier i r x

theorem comparison_jet (i j : Fin d) (C : ℝ) (x : Point d)
    (h : TwiceAtZero (fun t => f (x + t • axis j)) (p x j) (q x j))
    (h' : TwiceAtZero (fun t => f (mirror i x + t • axis j))
      (p (mirror i x) j) (q (mirror i x) j)) :
    TwiceAtZero (fun t => comparison i r C f (x + t • axis j))
      (p x j - p (mirror i x) j * flipSign i j - C * barrierFirst i j r x)
      (q x j - q (mirror i x) j - C * barrierSecond i j) := by
  simp only [comparison, mirror_shift]
  simpa only [flipSign_sq, mul_one] using
    (h.sub (h'.scale (flipSign i j))).sub ((barrier_jet i j r x).mul C)

theorem comparison_nonpos (i : Fin d) (hr : 0 < r) (hM : 0 < M)
    (hc : ContinuousOn f (closedBall 0 r))
    (hb : ∀ x, ‖x‖ ≤ r → |f x| ≤ M)
    (hd : ∀ x, ‖x‖ ≤ r → ∀ j, TwiceAtZero (fun t => f (x + t • axis j)) (p x j) (q x j))
    (hΔ : ∀ x, ‖x‖ ≤ r → ∑ j, q x j = 0) :
    ∀ x ∈ closedBall (0 : Point d) r ∩ {x | 0 ≤ x i},
      comparison i r (2 * M / r ^ 2) f x ≤ 0 := by
  let C := 2 * M / r ^ 2
  have hC : 0 < C := by unfold C; positivity
  have hcoord : Continuous (fun x : Point d => x i) := by fun_prop
  have hrfl : MapsTo (mirror i) (closedBall 0 r) (closedBall 0 r) := by
    intro x hx
    simpa only [mem_closedBall, dist_zero_right, mirror_norm] using
      (show ‖x‖ ≤ r by simpa only [mem_closedBall, dist_zero_right] using hx)
  have hcont : ContinuousOn (comparison i r C f) (closedBall 0 r) :=
    (hc.sub (hc.comp (mirror_continuous i).continuousOn hrfl)).sub
      (continuousOn_const.mul (barrier_continuous i r).continuousOn)
  refine strict_maximum ((isCompact_closedBall (0 : Point d) r).inter_right
    (isClosed_le continuous_const hcoord)) _ (hcont.mono inter_subset_left) ?_
  rintro x ⟨hx,hx'⟩ hpos
  have hn : ‖x‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hn' : ‖mirror i x‖ ≤ r := (mirror_norm i x).trans_le hn
  have hsmall := mul_le_mul_of_nonneg_left (barrier_nonneg i r x hn hx') hC.le
  change 0 < f x - f (mirror i x) - C * barrier i r x at hpos
  have hi : 0 < x i := by
    refine lt_of_le_of_ne hx' fun he => ?_
    have he' : mirror i x = x := by simp [mirror, ← he]
    rw [he', sub_self] at hpos
    exact (not_lt_of_ge (sub_nonpos.mpr ((mul_nonneg hC.le (sq_nonneg _)).trans hsmall))) hpos
  have hlt : ‖x‖ < r := by
    refine lt_of_le_of_ne hn fun he => ?_
    rw [he, show C * r ^ 2 = 2 * M from div_mul_cancel₀ _ (by positivity)] at hsmall
    linarith only [hpos, hsmall, (abs_le.mp (hb x hn)).2, (abs_le.mp (hb _ hn')).1]
  have hnh : closedBall (0 : Point d) r ∩ {x | 0 ≤ x i} ∈ 𝓝 x :=
    inter_mem (closedBall_mem_nhds_of_mem (by simpa [mem_ball] using hlt))
      ((hcoord.tendsto x) (Ici_mem_nhds hi))
  refine ⟨hnh, _, _, fun j => comparison_jet i j C x (hd x hn j)
    (hd _ hn' j), ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hΔ x hn, hΔ _ hn', barrier_laplacian]
  linarith only [hC]

theorem gradient_upper (i : Fin d) (hr : 0 < r) (hM : 0 < M)
    (hc : ContinuousOn f (closedBall 0 r))
    (hb : ∀ x, ‖x‖ ≤ r → |f x| ≤ M)
    (hd : ∀ x, ‖x‖ ≤ r → ∀ j, TwiceAtZero (fun t => f (x + t • axis j)) (p x j) (q x j))
    (hΔ : ∀ x, ‖x‖ ≤ r → ∑ j, q x j = 0) :
    p 0 i ≤ (d + 1 : ℝ) * M / r := by
  have he : mirror i 0 = 0 := by simp [mirror]
  have hx := hd 0 (by simpa using hr.le) i
  have h₀ := (comparison_jet (r := r) i i (2 * M / r ^ 2) 0 hx
    (hd _ (by simpa [he] using hr.le) i)).first
  have hn := comparison_nonpos i hr hM hc hb hd hΔ
  have h : p 0 i - p (mirror i 0) i * flipSign i i -
      2 * M / r ^ 2 * barrierFirst i i r 0 ≤ 0 := by
    apply le_of_tendsto h₀.tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have ht₀ : 0 < t := ht.1
    have hmem : t • axis i ∈ closedBall (0 : Point d) r ∩ {x | 0 ≤ x i} := by
      constructor
      · simpa only [mem_closedBall, dist_zero_right, norm_smul, norm_axis, mul_one,
          Real.norm_eq_abs, abs_of_pos ht₀] using (show t ≤ r from ht.2.le)
      · change 0 ≤ (t • axis i) i
        simpa [axis_coord] using ht₀.le
    have hp := hn _ hmem
    change t⁻¹ * (comparison i r (2 * M / r ^ 2) f (0 + (0 + t) • axis i) -
      comparison i r (2 * M / r ^ 2) f (0 + (0 : ℝ) • axis i)) ≤ 0
    simp only [zero_add, zero_smul, comparison, he, barrier, norm_zero,
      PiLp.zero_apply, zero_pow (by decide : 2 ≠ 0), sub_self, mul_zero, add_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht₀.le) hp
  have hm : 2 * M / r ^ 2 * ((d + 1 : ℝ) * r) = 2 * ((d + 1 : ℝ) * M / r) := by
    field_simp
  simp only [he, flipSign, ite_true, barrierFirst, PiLp.zero_apply, axis_coord, mul_zero,
    zero_add, sub_zero, mul_one, hm] at h
  linarith

theorem gradient_bound (i : Fin d) (hr : 0 < r) (hM : 0 < M)
    (hc : ContinuousOn f (closedBall 0 r))
    (hb : ∀ x, ‖x‖ ≤ r → |f x| ≤ M)
    (hd : ∀ x, ‖x‖ ≤ r → ∀ j, TwiceAtZero (fun t => f (x + t • axis j)) (p x j) (q x j))
    (hΔ : ∀ x, ‖x‖ ≤ r → ∑ j, q x j = 0) :
    |p 0 i| ≤ (d + 1 : ℝ) * M / r := by
  refine abs_le.mpr ⟨?_, gradient_upper i hr hM hc hb hd hΔ⟩
  have h := gradient_upper (f := fun x => -1 * f x) (p := fun x j => -1 * p x j)
    (q := fun x j => -1 * q x j) i hr hM (continuousOn_const.mul hc)
    (fun x hx => by simpa using hb x hx)
    (fun x hx j => (hd x hx j).mul (-1)) (fun x hx => by rw [← Finset.mul_sum, hΔ x hx, mul_zero])
  linarith

end NavierStokes.Potential
