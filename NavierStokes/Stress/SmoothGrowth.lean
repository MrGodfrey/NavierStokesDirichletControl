module

public import NavierStokes.Stress.Scale
public import Mathlib.Algebra.Algebra.Hom

/-!
# Counting the spatial losses in mixed derivatives

Differentiating a slow coefficient costs no powers of N. When a
derivative hits the phase it contributes a factor bounded by N to
the weight of the direction, which will be one in space and zero
in slow time. Inducting on an ordered derivative list retains all
Leibniz terms without having to permute any derivatives.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

variable {A X J : Type*} [CommRing A] [Algebra ℝ A]
variable (d : J → A →ₗ[ℝ] A)

/-- Apply directions in the indicated order, first element first. -/
def mixed : List J → A →ₗ[ℝ] A
  | [] => LinearMap.id
  | j :: js => (mixed js).comp (d j)

@[simp] theorem mixed_nil (f : A) : mixed d [] f = f := rfl

@[simp] theorem mixed_cons (j : J) (js : List J) (f : A) :
    mixed d (j :: js) f = mixed d js (d j f) := rfl

/-- All assignments of the ordered derivatives to the two factors. A list,
rather than a set, retains multiplicities when directions repeat. -/
def derivativeSplits : List J → List (List J × List J)
  | [] => [([], [])]
  | j :: js =>
    (derivativeSplits js).map (fun p => (j :: p.1, p.2)) ++
    (derivativeSplits js).map (fun p => (p.1, j :: p.2))

theorem mixed_mul (leib : ∀ j f g, d j (f * g) = d j f * g + f * d j g)
    (js : List J) (f g : A) :
    mixed d js (f * g) =
      ((derivativeSplits js).map (fun p => mixed d p.1 f * mixed d p.2 g)).sum := by
  induction js generalizing f g with
  | nil => simp [derivativeSplits]
  | cons j js ih =>
    rw [mixed_cons, leib, map_add, ih, ih]
    simp only [derivativeSplits, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, mixed_cons]

def order (w : J → ℕ) (js : List J) : ℕ := (js.map w).sum

@[simp] theorem order_nil (w : J → ℕ) : order w [] = 0 := rfl

@[simp] theorem order_cons (w : J → ℕ) (j : J) (js : List J) :
    order w (j :: js) = w j + order w js := rfl

/-- Uniform in the entire parameter range and at all evaluation points. -/
def Growth (ev : X → A →ₐ[ℝ] ℝ) (k : ℕ) (f : ℝ → A) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ x, |ev x (f N)| ≤ C * N ^ k

namespace Growth

variable {ev : X → A →ₐ[ℝ] ℝ} {k l : ℕ} {f g : ℝ → A}

theorem const (c : ℝ) : Growth ev 0 (fun _ => algebraMap ℝ A c) := by
  refine ⟨|c|, abs_nonneg _, fun N _ x => ?_⟩
  simp

theorem mono (h : Growth ev k f) (hkl : k ≤ l) : Growth ev l f := by
  obtain ⟨C, hc, b⟩ := h
  exact ⟨C, hc, fun N hn x =>
    (b N hn x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hkl) hc)⟩

theorem add (hf : Growth ev k f) (hg : Growth ev k g) :
    Growth ev k (fun N => f N + g N) := by
  obtain ⟨C, hc, b⟩ := hf
  obtain ⟨D, hd, e⟩ := hg
  refine ⟨C + D, add_nonneg hc hd, fun N hn x => ?_⟩
  rw [map_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (b N hn x) (e N hn x))

theorem neg (hf : Growth ev k f) : Growth ev k (fun N => -f N) := by
  obtain ⟨C, hc, b⟩ := hf
  refine ⟨C, hc, fun N hn x => ?_⟩
  rw [map_neg, abs_neg]
  exact b N hn x

theorem sum {I : Type*} [Fintype I] {u : I → ℝ → A} (h : ∀ i, Growth ev k (u i)) :
    Growth ev k (fun N => ∑ i, u i N) := by
  unfold Growth at h
  choose C hc b using h
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hc i), fun N hn x => ?_⟩
  rw [map_sum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => b i N hn x)

theorem mul (hf : Growth ev k f) (hg : Growth ev l g) :
    Growth ev (k + l) (fun N => f N * g N) := by
  obtain ⟨C, hc, b⟩ := hf
  obtain ⟨D, hd, e⟩ := hg
  refine ⟨C * D, mul_nonneg hc hd, fun N hn x => ?_⟩
  rw [map_mul, abs_mul, pow_add, mul_mul_mul_comm C]
  exact mul_le_mul (b N hn x) (e N hn x) (abs_nonneg _)
    (mul_nonneg hc (pow_nonneg (zero_le_one.trans hn) _))

theorem phase_factor (hf : Growth ev k f) (c : ℝ) (m : ℕ) :
    Growth ev (m + k) (fun N => (N ^ m * c) • f N) := by
  obtain ⟨C, hc, b⟩ := hf
  refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hc, fun N hn x => ?_⟩
  have np := pow_nonneg (zero_le_one.trans hn) m
  rw [map_smul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg np, pow_add,
    mul_mul_mul_comm |c|, mul_comm |c|]
  exact mul_le_mul_of_nonneg_left (b N hn x) (mul_nonneg np (abs_nonneg _))

theorem inv_sq (hf : Growth ev (2 + k) f) : Growth ev k (fun N => (N⁻¹ ^ 2) • f N) := by
  obtain ⟨C, hc, b⟩ := hf
  refine ⟨C, hc, fun N hn x => ?_⟩
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (b N hn x) (sq_nonneg _)).trans_eq ?_
  rw [pow_add, inv_pow, mul_left_comm, inv_mul_cancel_left₀
    (pow_ne_zero _ (zero_lt_one.trans_le hn).ne')]

end Growth

/-- Uniform control of slow coefficients allows them to depend on N. -/
def Slow (ev : X → A →ₐ[ℝ] ℝ) (α : ℝ → A) : Prop :=
  ∀ js, Growth ev 0 (fun N => mixed d js (α N))

theorem phase_growth (ev : X → A →ₐ[ℝ] ℝ) (w : J → ℕ)
    (leib : ∀ j f g, d j (f * g) = d j f * g + f * d j g)
    (φ : Bool → ℝ → A) (b : Bool → J → ℝ)
    (bounded : ∀ q, Growth ev 0 (φ q))
    (phase : ∀ q j N, d j (φ q N) = (N ^ w j * b q j) • φ (!q) N)
    (js : List J) (α : ℝ → A) (hα : Slow d ev α) (q : Bool) :
    Growth ev (order w js) (fun N => mixed d js (α N * φ q N)) := by
  induction js generalizing α q with
  | nil => exact (hα []).mul (bounded q)
  | cons j js ih =>
    have h₁ := ih (fun N => d j (α N)) (fun ks => hα (j :: ks)) q
    have h₂ := (ih α hα (!q)).phase_factor (b q j) (w j)
    simp only [mixed_cons, leib, phase, mul_smul_comm, map_add, map_smul, order_cons]
    exact (h₁.mono (Nat.le_add_left _ _)).add h₂

/-- Two spatial differentiations consume precisely the N⁻² prefactor of
the potential, preserving the desired order for all remaining directions. -/
theorem second_derivative_growth (ev : X → A →ₐ[ℝ] ℝ) (w : J → ℕ)
    (u : ℝ → A) (hu : ∀ js, Growth ev (order w js) (fun N => mixed d js (u N)))
    (i j : J) (hi : w i = 1) (hj : w j = 1) (js : List J) :
    Growth ev (order w js)
      (fun N => mixed d js (d i (d j ((N⁻¹ ^ 2) • u N)))) := by
  have h := hu (j :: i :: js)
  rw [order_cons, order_cons, hj, hi, ← Nat.add_assoc] at h
  simp only [map_smul]
  exact h.inv_sq

section Spatial

variable {I : Type*} [Fintype I] (idx : I → J)

/-- Scalar vertical input associated to a compact potential. -/
def verticalInput (ψ : A) : A := ∑ i, d (idx i) (d (idx i) ψ)

theorem vertical_input_growth (ev : X → A →ₐ[ℝ] ℝ) (w : J → ℕ)
    (hw : ∀ i, w (idx i) = 1)
    (u : ℝ → A) (hu : ∀ js, Growth ev (order w js) (fun N => mixed d js (u N)))
    (js : List J) :
    Growth ev (order w js)
      (fun N => mixed d js (verticalInput d idx ((N⁻¹ ^ 2) • u N))) := by
  simp only [verticalInput, map_sum]
  exact Growth.sum (u := fun i N => mixed d js (d (idx i) (d (idx i) ((N⁻¹ ^ 2) • u N))))
    fun i => second_derivative_growth d ev w u hu _ _ (hw i) (hw i) js

theorem potential_growth [DecidableEq I] (ev : X → A →ₐ[ℝ] ℝ) (w : J → ℕ)
    (hw : ∀ i, w (idx i) = 1)
    (u : ℝ → A) (hu : ∀ js, Growth ev (order w js) (fun N => mixed d js (u N)))
    (v i : I) (js : List J) :
    Growth ev (order w js)
      (fun N => mixed d js (potential (fun k => d (idx k)) v ((N⁻¹ ^ 2) • u N) i)) := by
  have h := (second_derivative_growth d ev w u hu _ _ (hw i) (hw v) js).neg
  by_cases hi : i = v
  · simp only [potential, ite_eq_left hi, map_add, map_neg]
    exact h.add (vertical_input_growth d idx ev w hw u hu js)
  · simp only [potential, ite_eq_right hi, add_zero, map_neg]
    exact h

end Spatial

end
end NavierStokes.Stress
