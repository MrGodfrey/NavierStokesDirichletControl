module

public import NavierStokes.Three.Exterior
public import NavierStokes.Linear.SmoothingFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two time scales, including the orthogonal phases at equal frequency. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

abbrev Index (ι J : Type) := (ι × Bool) ⊕ J

def offset : Index ι J → ℝ
  | .inl (_, true) => π / 2
  | _ => 0

def rate (n : ι → ℕ) (l : J → ℕ) (δ : ℝ) : Index ι J → ℝ
  | .inl (i,_) => (n i : ℝ) / δ^2
  | .inr j => (l j : ℝ) / (δ^4)^2

def tone (n : ι → ℕ) (l : J → ℕ) (δ : ℝ) (i : Index ι J) (t : ℝ) : ℝ :=
  cos (rate n l δ i * t + offset i)

structure Phases (ν θ : ι → ℝ) (δ : ℝ) : Prop where
  positive : ∀ i, 1 ≤ ν i * δ^2
  gap : ∀ i j, ν i ≠ ν j → 1 ≤ |ν i-ν j| * δ^2
  quadrature : ∀ i j, ν i = ν j → i ≠ j → cos (θ i - θ j) = 0

theorem phases {n : ι → ℕ} {l : J → ℕ}
    (hn : Function.Injective n) (hp : ∀ i, 0 < n i)
    (hl : Function.Injective l) (hq : ∀ j, 0 < l j)
    (hd : δ ∈ Ioc 0 1) (hs : ∀ i, ((n i : ℝ)+1)*δ^6 ≤ 1) :
    Phases (rate n l δ) offset δ := by
  have hd' := hd.1
  have he := Separated.natural hn hp hd'
  have hc := Separated.natural hl hq (pow_pos hd' 4)
  have hp' : (δ^4)^2 ≤ δ^2 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hd'.le hd.2 (by decide)
  have hm (i : ι) (j : J) : 1 ≤ ((l j : ℝ) / (δ^4)^2 - (n i : ℝ)/δ^2)*δ^2 := by
    have hj : 1 ≤ (l j : ℝ) := by exact_mod_cast hq j
    rw [sub_mul,div_mul_cancel₀ _ (pow_pos hd' 2).ne',le_sub_iff_add_le,add_comm]
    calc
      _ ≤ (l j : ℝ)/δ^6 := (le_div_iff₀ (pow_pos hd' 6)).mpr ((hs i).trans hj)
      _ = _ := by field_simp
  have hz (i : ι) (j : J) : (n i : ℝ)/δ^2 ≠ (l j : ℝ)/(δ^4)^2 := by
    intro h
    have := hm i j
    rw [h,sub_self,zero_mul] at this
    exact one_ne_zero (le_antisymm this zero_le_one)
  constructor
  · rintro (⟨i,_⟩|j)
    · exact he.positive i
    · exact (hc.positive j).trans (mul_le_mul_of_nonneg_left hp' (by positivity))
  · rintro (⟨i,c⟩|i) (⟨j,d⟩|j) hne
    · exact he.gap i j (fun h => hne (by simp [rate,h]))
    · rw [abs_sub_comm]
      exact (hm i j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    · exact (hm j i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    · refine (hc.gap i j (fun h => hne (by simp [h]))).trans ?_
      exact mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
  · rintro (⟨i,c⟩|i) (⟨j,d⟩|j) heq hne
    · obtain rfl : i = j := he.injective heq
      cases c <;> cases d <;> simp_all only [offset,ne_eq,not_true_eq_false,sub_zero,
        zero_sub,cos_neg,cos_pi_div_two]
    · exact (hz i j heq).elim
    · exact (hz j i heq.symm).elim
    · exact (hne (congrArg Sum.inr (hc.injective heq))).elim

theorem Exterior.phases (M : Exterior D Q ι) {l : J → ℕ} (hl : Function.Injective l)
    (hq : ∀ j, 0 < l j) (hd : δ ∈ Ioc 0 1) (hs : ∀ i, ((M.n i : ℝ)+1)*δ^6 ≤ 1) :
    Phases (rate M.n l δ) offset δ :=
  Three.phases M.inj M.pos hl hq hd hs

end NavierStokes.Three
