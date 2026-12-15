module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# External real waves with a frequency-dependent first moment

For the moment correction at lines 3558–3583, replace one wave by two
whose frequencies are perfect squares. Their first-order moments have
the same weighted factor 1/P for every pair. Only fixed constants are
square-rooted in the polynomial amplitude, never a time-varying input.
This calculation takes the dependence of the first-order moment on
the inverse square root of frequency as input to the model.
-/

@[expose] public section

namespace NavierStokes.Stress.External

noncomputable section

variable {L V : Type*} [Fintype L] [DecidableEq L] [AddCommGroup V] [Module ℝ V]

def amplitude (c a : L → ℝ) (χ : ℝ) (k l : L) : ℝ :=
  Real.sqrt (c l) * (a k / (2 * c k) + if k = l then χ else 0)

omit [Fintype L] in
theorem amplitude_sq (c a : L → ℝ) (hc : ∀ k, 0 < c k) (χ : ℝ) (k l : L) :
    amplitude c a χ k l ^ 2 =
      (a k / (2 * c k)) ^ 2 * c l + if k = l then χ * a k + χ ^ 2 * c k else 0 := by
  rw [amplitude, mul_pow, Real.sq_sqrt (hc l).le]
  split
  · subst l
    have h := (hc k).ne'
    field_simp
    ring
  · ring

/-- A strictly positive linear dependence kills the two unwanted terms
in the sum of squares. The middle term gives the prescribed linear moment. -/
theorem polynomial_cone (v : L → V) (c a : L → ℝ) (hc : ∀ k, 0 < c k)
    (dep : ∑ l, c l • v l = 0) (χ : ℝ) :
    ∑ k, ∑ l, amplitude c a χ k l ^ 2 • v l = χ • ∑ k, a k • v k := by
  have row (k : L) : ∑ l, amplitude c a χ k l ^ 2 • v l =
      χ • (a k • v k) + χ ^ 2 • (c k • v k) := by
    simp only [amplitude_sq c a hc, add_smul, mul_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum, dep, smul_zero, zero_add]
    simp [ite_smul, add_smul, mul_smul]
  simp only [row, Finset.sum_add_distrib, ← Finset.smul_sum, dep, smul_zero, add_zero]

/-- The labels are the positive integers strictly below P. -/
abbrev Label (P : ℕ) := {i : ℕ // 1 ≤ i ∧ i < P}

def freq (P : ℕ) (i : Label P) (b : Bool) : ℕ :=
  (if b then P + i.val else i.val) ^ 2

theorem freq_positive {P : ℕ} (i : Label P) (b : Bool) : 0 < freq P i b := by
  have hi := i.property.1
  unfold freq
  apply pow_pos
  split <;> omega

theorem freq_injective (P : ℕ) : Function.Injective
    (fun p : Label P × Bool => freq P p.1 p.2) := by
  rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨j, hj⟩, z⟩ h
  apply Nat.pow_left_injective (by decide : 2 ≠ 0) at h
  cases b <;> cases z <;> simp at h ⊢ <;> omega

def weight (P : ℕ) (i : Label P) : ℝ := (i.val : ℝ) ^ 2 / (P : ℝ) ^ 2

theorem weight_bounds {P : ℕ} (i : Label P) :
    0 < weight P i ∧ 0 < 1 - weight P i := by
  have hi : (0 : ℝ) < i.val := Nat.cast_pos.mpr i.property.1
  have hip : (i.val : ℝ) < P := Nat.cast_lt.mpr i.property.2
  have hp := hi.trans hip
  unfold weight
  refine ⟨by positivity, sub_pos.mpr ((div_lt_one (by positivity)).mpr ?_)⟩
  exact pow_lt_pow_left₀ hip hi.le (by decide)

theorem inverse_weight {P : ℕ} (i : Label P) :
    weight P i / (i.val : ℝ) + (1 - weight P i) / ((P : ℝ) + i.val) = 1 / (P : ℝ) := by
  have hi : (0 : ℝ) < i.val := Nat.cast_pos.mpr i.property.1
  have hp := hi.trans (Nat.cast_lt.mpr i.property.2 : (i.val : ℝ) < P)
  unfold weight
  field_simp
  ring

/-- The labels can be chosen injectively on any finite family. -/
def label (P : ℕ) (h : Fintype.card L < P) (k : L) : Label P :=
  ⟨(Fintype.equivFin L k).val + 1, by
    have hk := (Fintype.equivFin L k).isLt
    omega⟩

omit [DecidableEq L] in
theorem label_injective (P : ℕ) (h : Fintype.card L < P) :
    Function.Injective (label P h) := by
  intro i j he
  apply (Fintype.equivFin L).injective
  apply Fin.ext
  exact Nat.add_right_cancel (congrArg Subtype.val he)

omit [DecidableEq L] in
theorem assigned_injective (P : ℕ) (h : Fintype.card L < P) :
    Function.Injective (fun p : L × Bool => freq P (label P h p.1) p.2) := by
  intro p q he
  have heq : (label P h p.1, p.2) = (label P h q.1, q.2) := freq_injective P he
  have hb := congrArg Prod.snd heq
  exact Prod.ext (label_injective P h (congrArg Prod.fst heq)) hb

/-- The frequency (2P)² and every larger integer remain free. -/
theorem freq_upper {P : ℕ} (i : Label P) (b : Bool) : freq P i b < (2 * P) ^ 2 := by
  have h := i.property.2
  unfold freq
  apply Nat.pow_lt_pow_left _ (by decide)
  split <;> omega

/-- Two spare positive frequencies can be assigned to the torque modes.
The formulation also covers an empty external family. -/
theorem torque_reserve (P : ℕ) :
    ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ n₁ < n₂ ∧ ∀ (i : Label P) (b : Bool), freq P i b < n₁ := by
  refine ⟨(2 * P) ^ 2 + 1, (2 * P) ^ 2 + 2, by omega, by omega, ?_⟩
  intro i b
  exact (freq_upper i b).trans (Nat.lt_succ_self _)

/-- Frequency-dependent moment of a real external mode. -/
def moment (v₀ v₁ : V) (δ : ℝ) (n : ℕ) : V :=
  v₀ + (δ / Real.sqrt n) • v₁

def splitAmplitude {P : ℕ} (i : Label P) (b : Bool) (x : ℝ) : ℝ :=
  Real.sqrt (if b then 1 - weight P i else weight P i) * x

omit [Fintype L] in
theorem split_zero {P : ℕ} (i : Label P) (b : Bool) (c a : L → ℝ) (k l : L)
    (ha : a k = 0) :
    splitAmplitude i b (amplitude c a 0 k l) = 0 := by
  simp [splitAmplitude, amplitude, ha]

theorem effective_moment {P : ℕ} (i : Label P) (x δ : ℝ) (v₀ v₁ : V) :
    splitAmplitude i false x ^ 2 • moment v₀ v₁ δ (freq P i false) +
    splitAmplitude i true x ^ 2 • moment v₀ v₁ δ (freq P i true) =
      x ^ 2 • (v₀ + (δ / (P : ℝ)) • v₁) := by
  have hw := weight_bounds i
  have ha : Real.sqrt (freq P i false : ℝ) = i.val := by
    simp [freq, Nat.cast_pow, Real.sqrt_sq]
  have hb : Real.sqrt (freq P i true : ℝ) = (P : ℝ) + i.val := by
    simp only [freq, ↓reduceIte, Nat.cast_pow, Nat.cast_add]
    exact Real.sqrt_sq (by positivity)
  simp only [splitAmplitude, moment, ↓reduceIte, Bool.false_eq_true, mul_pow,
    Real.sq_sqrt hw.1.le, Real.sq_sqrt hw.2.le, ha, hb]
  rw [show δ / (P : ℝ) = δ * (1 / (P : ℝ)) by ring, ← inverse_weight i]
  module

/-- Simultaneous polynomial moment correction with a separate positive,
distinct pair of temporal frequencies for each ordered pair (k,l). -/
theorem external_moments (P : ℕ) (h : Fintype.card (L × L) < P)
    (v₀ v₁ : L → V) (δ : ℝ) (c a : L → ℝ) (hc : ∀ k, 0 < c k)
    (dep : ∑ l, c l • (v₀ l + (δ / (P : ℝ)) • v₁ l) = 0) (χ : ℝ) :
    ∑ k, ∑ l, ∑ b : Bool,
      splitAmplitude (label P h (k,l)) b (amplitude c a χ k l) ^ 2 •
        moment (v₀ l) (v₁ l) δ (freq P (label P h (k,l)) b) =
      χ • ∑ k, a k • (v₀ k + (δ / (P : ℝ)) • v₁ k) := by
  rw [← polynomial_cone (fun k => v₀ k + (δ / (P : ℝ)) • v₁ k) c a hc dep χ]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_bool, add_comm]
  exact effective_moment _ _ _ _ _

end
end NavierStokes.Stress.External
