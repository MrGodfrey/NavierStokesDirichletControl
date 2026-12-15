module

public import NavierStokes.Linear.SmoothingModes
public import NavierStokes.Linear.SmoothingEarly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families of derivative modes and the mean-free quadratic stress -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {ι : Type} {ν : ι → ℝ} {a b δ A B : ℝ} {k : ℕ}

structure Separated (ν : ι → ℝ) (δ : ℝ) : Prop where
  positive : ∀ i, 1 ≤ ν i * δ^2
  gap : ∀ i j, i ≠ j → 1 ≤ |ν i-ν j| * δ^2

theorem Separated.injective (h : Separated ν δ) : Function.Injective ν := by
  intro i j he
  by_contra hn
  have hi := h.gap i j hn
  rw [he,sub_self,abs_zero,zero_mul] at hi
  linarith only [hi]

theorem Separated.abs (h : Separated ν δ) (i : ι) : 1 ≤ |ν i| * δ^2 :=
  (h.positive i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))

theorem Separated.plus (h : Separated ν δ) (i j : ι) : 1 ≤ |ν i+ν j| * δ^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  rw [add_mul]
  linarith only [h.positive i,h.positive j]

theorem Separated.natural {m : ι → ℕ} (hi : Function.Injective m)
    (hp : ∀ i, 0 < m i) (hδ : 0 < δ) :
    Separated (fun i => (m i : ℝ) / δ^2) δ := by
  have hn := pow_pos hδ 2
  constructor
  · intro i
    rw [div_mul_cancel₀ _ hn.ne']
    exact_mod_cast hp i
  intro i j he
  rw [← sub_div,abs_div,abs_of_pos hn,div_mul_cancel₀ _ hn.ne']
  rcases lt_or_gt_of_ne (hi.ne he) with h|h
  · refine (le_neg.mpr ?_).trans (neg_le_abs _)
    rw [sub_le_iff_le_add,← sub_eq_neg_add,le_sub_iff_add_le]
    exact_mod_cast h
  · refine le_trans ?_ (le_abs_self _)
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast h

structure Amplitude (a b : ℝ) (k : ℕ) (A : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : tsupport f ⊆ Ioo a b
  bound : ∀ t ∈ Ioo a b, |iteratedDeriv k f t| ≤ A

variable [Fintype ι]

def family (ν : ι → ℝ) (P H : ι → ℝ → ℝ) (Q : ι → ι → ℝ → ℝ) (t : ℝ) :=
  (∑ i, (P i t * Real.cos (ν i*t) - ν i * (H i t * Real.sin (ν i*t)))) +
    ∑ i, ∑ j, Q i j t * (Real.cos (ν i*t) * Real.cos (ν j*t) - if ν i = ν j then 1/2 else 0)

theorem family_bound (hab : a ≤ b) (hl : b-a ≤ 1) (hν : Separated ν δ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {P H : ι → ℝ → ℝ} {Q : ι → ι → ℝ → ℝ}
    (hp : ∀ i, Amplitude a b k A (P i)) (hh : ∀ i, Amplitude a b (k+1) A (H i))
    (hq : ∀ i j, Amplitude a b 1 B (Q i j)) :
    Captured a b (family ν P H Q)
      (2 * Fintype.card ι * δ^(2*k) * A + (Fintype.card ι : ℝ)^2 * δ^2 * B) := by
  have h₁ (i : ι) : Captured a b
      (fun t => P i t * Real.cos (ν i*t) - ν i * (H i t * Real.sin (ν i*t)))
      (δ^(2*k)*A+δ^(2*k)*A) := by
    have h := Captured.cos hab hl (hν.abs i) hA 0 (hp i).smooth (hp i).support (hp i).bound
    have g := Captured.speed hab hl (hν.abs i) hA (Real.pi/2)
      (hh i).smooth (hh i).support (hh i).bound
    refine (h.add g).congr fun t _ => ?_
    rw [add_zero,Real.cos_add_pi_div_two]
    ring
  have h₂ (i j : ι) := Captured.product hab hl (hν.plus i j)
    (fun he => hν.gap i j (fun hij => he (congrArg ν hij))) hB
    (hq i j).smooth (hq i j).support (hq i j).bound
  have h := (Captured.sum Finset.univ (fun i _ => h₁ i)).add
    (Captured.sum Finset.univ (fun i _ => Captured.sum Finset.univ (fun j _ => h₂ i j)))
  refine h.mono ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact le_of_eq (by ring)

end Smoothing
end NavierStokes.Linear
