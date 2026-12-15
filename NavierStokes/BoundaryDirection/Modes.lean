module

public import NavierStokes.BoundaryDirection.Cells
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Real and imaginary components of a finite family of odd modes -/

@[expose] public section

open Set Filter Complex
open scoped Real ContDiff Topology ComplexConjugate RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Layers

variable {ι : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z : Point d}

def part (n : ℕ) (hn : Odd n) (i : Bool) : Tone :=
  ⟨n,hn,if i then I else 1⟩

theorem part_mean {n : ℕ} (hn : Odd n) (i j : Bool) :
    (part n hn i).mean (part n hn j) =
      (if i = false ∧ j = true then -1 else 1) / denom n := by
  have h := (part n hn i).pos
  change 0 < n at h
  cases i <;> cases j <;> simp [Tone.mean,part,drift_same h]

theorem split_mean {n : ℕ} (hn : Odd n) (A : Bool → E) (F : Bool → ℝ) :
    (∑ i : Bool, ∑ j : Bool, (part n hn i).mean (part n hn j) • (F j • A i)) =
      (denom n)⁻¹ • ((F false - F true) • A false + (F false + F true) • A true) := by
  simp only [Fintype.sum_bool,part_mean,Bool.true_eq_false,Bool.false_eq_true,
    and_self,ite_true,false_and,and_false,ite_false,div_eq_mul_inv]
  module

variable [Fintype ι]

def average (a : ι → Tone) (A : ι → E) (F : ι → ℝ) :=
  ∑ i, ∑ j, (a i).mean (a j) • (F j • A i)

theorem average_split (n : ι → ℕ) (hn : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (A : ι × Bool → E) (F : ι × Bool → ℝ) :
    average (fun m => part (n m.1) (hn m.1) m.2) A F =
      ∑ i, (denom (n i))⁻¹ •
        ((F (i,false) - F (i,true)) • A (i,false) +
          (F (i,false) + F (i,true)) • A (i,true)) := by
  classical
  simp only [average,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (split_mean (hn i) (fun k => A (i,k)) (fun l => F (i,l)))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    have h : n i ≠ n j := fun e => hji (hi e).symm
    simp [Tone.mean,drift,part,h]
  · simp

variable [Fintype (Index D z)]

abbrev Band (D : Domain d) (z : Point d) := Mode D z × Bool

def bandTone (j : Band D z) := part (frequency j.1) (frequency_odd j.1) j.2

theorem average_eq (S : Frame T z) {χ : SpaceTime d → ℝ}
    {g : SpaceTime d → Point d} {p : SpaceTime d}
    (hx : p.2 ∈ frontier D.carrier) (htan : ⟪D.normal p.2,g p⟫ = 0)
    (hs : g p ≠ 0 → p.2 ∈ S.area ∧ χ p = 1)
    (A : Band D z → Point d) (F : Band D z → ℝ) (R : Mode D z → Point d)
    (he : ∀ m, (F (m,false) - F (m,true)) • A (m,false) +
        (F (m,false) + F (m,true)) • A (m,true) =
        amplitude S m χ g p ^ 2 • NormalWave.direction D (orient m) p.2 + R m) :
    average bandTone A F =
      g p + ∑ m, (denom (frequency m))⁻¹ • R m := by
  rw [show average bandTone A F = _ from
    average_split frequency frequency_odd frequency_injective A F]
  refine Eq.trans ?_ (congrArg (· + ∑ m, (denom (frequency m))⁻¹ • R m)
    (synthesis S hx htan hs))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [he,smul_add,smul_smul,leading,div_eq_inv_mul]

end NavierStokes.BoundaryDirection
