module

public import NavierStokes.Spaces.HighDistribution

/-!
# Finite-order L² regularity of test functionals
-/

@[expose] public section

open Set MeasureTheory NavierStokes.Stress
open scoped Distributions ContDiff

noncomputable section

namespace NavierStokes.Domain.High

variable {d : ℕ} {D : Domain d} {n : ℕ} {T U : Dist D}

/-- All distributional derivatives through the given order are L². -/
def Reg : ℕ → Dist D → Prop
  | 0, T => ∃ u, T = ofL2 D u
  | n+1, T => Reg n T ∧ ∀ i, Reg n (deriv i T)

theorem reg_ofL2 (u : D.Bulk ℝ) : Reg 0 (ofL2 D u) := ⟨u,rfl⟩

theorem reg_ofH1 (u : D.ScalarH1) : Reg 1 (ofL2 D u.val.fst) :=
  ⟨reg_ofL2 _,fun i => ⟨u.val.snd i,deriv_ofH1 i u⟩⟩

theorem Reg.lower (h : Reg (n+1) T) : Reg n T := by
  rw [Reg] at h
  exact h.1

theorem Reg.diff (h : Reg (n+1) T) (i : Fin d) : Reg n (deriv i T) := by
  rw [Reg] at h
  exact h.2 i

theorem Reg.base (h : Reg n T) : Reg 0 T := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.lower

theorem Reg.add (ht : Reg n T) (hu : Reg n U) : Reg n (T + U) := by
  induction n generalizing T U with
  | zero =>
    obtain ⟨u,rfl⟩ := ht
    obtain ⟨v,rfl⟩ := hu
    exact ⟨u+v,(map_add _ _ _).symm⟩
  | succ n ih =>
    exact ⟨ih ht.lower hu.lower,fun i => by rw [map_add]; exact ih (ht.diff i) (hu.diff i)⟩

theorem Reg.sub (ht : Reg n T) (hu : Reg n U) : Reg n (T - U) := by
  induction n generalizing T U with
  | zero =>
    obtain ⟨u,rfl⟩ := ht
    obtain ⟨v,rfl⟩ := hu
    exact ⟨u-v,(map_sub _ _ _).symm⟩
  | succ n ih =>
    exact ⟨ih ht.lower hu.lower,fun i => by rw [map_sub]; exact ih (ht.diff i) (hu.diff i)⟩

theorem Reg.times (ht : Reg n T) (a : Coeff d) : Reg n (mul a T) := by
  induction n generalizing T a with
  | zero =>
    obtain ⟨u,rfl⟩ := ht
    exact ⟨_,mul_ofL2 a u⟩
  | succ n ih =>
    exact ⟨ih ht.lower a,fun i => by
      rw [deriv_mul]
      exact (ih (ht.diff i) _).add (ih ht.lower _)⟩

theorem Reg.sum {A : Fin d → Dist D} (h : ∀ i, Reg n (A i)) : Reg n (∑ i, A i) := by
  induction n generalizing A with
  | zero =>
    choose u hu using h
    exact ⟨∑ i, u i,by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hu i⟩
  | succ n ih =>
    exact ⟨ih (fun i => (h i).lower),fun j => by
      rw [map_sum]
      exact ih (fun i => (h i).diff j)⟩

theorem Reg.exists_H1 {u : D.Bulk ℝ} (h : Reg 1 (ofL2 D u)) :
    ∃ v : D.ScalarH1, v.val.fst = u := by
  choose g hg using fun i => h.diff i
  let G : D.Derivs ℝ := WithLp.toLp 2 g
  have hG : D.HasGrad u G := fun i => (deriv_ofL2_iff _ _ _).mp (hg i)
  exact ⟨⟨WithLp.toLp 2 (u,G),hG⟩,rfl⟩

theorem Reg.hasTwoGrad {u : D.ScalarH1} (h : Reg 2 (ofL2 D u.val.fst)) : D.HasTwoGrad u := by
  intro i
  have hi := h.diff i
  rw [deriv_ofH1] at hi
  exact hi.exists_H1

def word (T : Dist D) : List (Fin d) → Dist D
  | [] => T
  | i :: l => deriv i (word T l)

theorem reg_word (h : ∀ n, Reg n T) (l : List (Fin d)) (n : ℕ) : Reg n (word T l) := by
  induction l generalizing n with
  | nil => exact h n
  | cons i l ih => exact (ih (n+1)).diff i

theorem hasAllGrad_of_reg {u : D.Bulk ℝ} (h : ∀ n, Reg n (ofL2 D u)) : D.HasAllGrad u := by
  choose g hg using fun l => reg_word h l 0
  refine ⟨g,ofL2_injective D (hg []).symm,?_⟩
  intro l i
  apply (deriv_ofL2_iff _ _ _).mp
  change deriv i (ofL2 D (g l)) = ofL2 D (g (i::l))
  rw [← hg,← hg,word]

theorem reg_of_tower {g : List (Fin d) → D.Bulk ℝ} (h : D.GradTower g)
    (l : List (Fin d)) (n : ℕ) : Reg n (ofL2 D (g l)) := by
  induction n generalizing l with
  | zero => exact reg_ofL2 _
  | succ n ih =>
    refine ⟨ih l,?_⟩
    intro i
    have he : deriv i (ofL2 D (g l)) = ofL2 D (g (i::l)) :=
      (deriv_ofL2_iff _ _ _).mpr (h l i)
    rw [he]
    exact ih _

theorem reg_of_all {u : D.Bulk ℝ} (h : D.HasAllGrad u) (n : ℕ) : Reg n (ofL2 D u) := by
  obtain ⟨g,rfl,hg⟩ := h
  exact reg_of_tower hg [] n

end NavierStokes.Domain.High
