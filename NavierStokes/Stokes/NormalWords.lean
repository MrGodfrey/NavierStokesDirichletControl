module

public import NavierStokes.Spaces.HighEstimate
public import NavierStokes.Stokes.NormalWeak

/-! # Finite lists of weak partial derivatives -/

@[expose] public section

open Set MeasureTheory
open scoped Distributions

noncomputable section

namespace NavierStokes.Domain.High

variable {d : ℕ} {D : Domain d} {k n : ℕ} {T : Dist D}

def emptyWord (d k : ℕ) : Words d k := ⟨[],Nat.zero_le k⟩

theorem word_snoc (T : Dist D) (l : List (Fin d)) (i : Fin d) :
    word T (l ++ [i]) = word (deriv i T) l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.cons_append,word,ih]

theorem word_zero (D : Domain d) (l : List (Fin d)) :
    word (0 : Dist D) l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [word,ih,map_zero]

theorem word_add (T U : Dist D) (l : List (Fin d)) :
    word (T+U) l = word T l + word U l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [word,ih,map_add]

theorem word_smul (c : ℝ) (T : Dist D) (l : List (Fin d)) :
    word (c • T) l = c • word T l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [word,ih,map_smul]

theorem continuous_word (D : Domain d) (l : List (Fin d)) (φ : 𝓓(D.region, ℝ)) :
    Continuous (fun u : D.Bulk ℝ => word (ofL2 D u) l φ) := by
  induction l generalizing φ with
  | nil => exact D.continuous_toDistribution_apply (E := ℝ) φ
  | cons i l ih => exact (ih (D.testPartial i φ)).neg

theorem Reg.mono (h : Reg k T) (hn : n ≤ k) : Reg n T := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih h.lower

theorem Reg.of_word (h : Reg k T) (l : List (Fin d)) (hl : l.length + n ≤ k) :
    Reg n (word T l) := by
  induction l generalizing n with
  | nil => exact h.mono (by simpa using hl)
  | cons i l ih =>
    simp only [List.length_cons] at hl
    exact (ih (n := n+1) (by omega)).diff i

theorem reg_of_words (h : ∀ l : Words d k, Reg 0 (word T l.val)) : Reg k T := by
  induction k generalizing T with
  | zero => exact h (emptyWord d 0)
  | succ k ih =>
    refine ⟨ih (fun l => h ⟨l.val,Nat.le_succ_of_le l.property⟩),fun i => ih ?_⟩
    intro l
    rw [← word_snoc]
    exact h ⟨l.val ++ [i],by
      change (l.val ++ [i]).length ≤ k + 1
      rw [List.length_append]
      exact Nat.succ_le_succ l.property⟩

end NavierStokes.Domain.High
