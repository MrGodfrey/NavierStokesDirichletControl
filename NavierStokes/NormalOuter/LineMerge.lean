module

public import NavierStokes.NormalOuter.LineRealize
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Assembly of seven phase packets with a single amplitude factor -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


variable {P Q : Family d}

theorem Sheet.sum {ι : Type} [Fintype ι] {R : ι → Family d} (hp : 0 ≤ p.1)
    (h : ∀ i, Sheet T J l δ p B (R i)) :
    Sheet T J l δ p (Fintype.card ι * B) (∑ i, R i) := by
  classical
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    refine ⟨contDiff_const,fun θ => ?_,fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl,
      fun θ t x _ _ => ?_⟩
    · simp
    rw [mul_zero]
    exact jet_zero _ _
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact ((h i).add ih).mono hp (le_of_eq (by ring))

def merge {E : Type} [AddCommGroup E] [Module ℝ E] (δ : ℝ) (a b c e f g h : E) :=
  (Real.sqrt δ)⁻¹ • a + Real.sqrt δ • ((b + δ • c) + (e + δ • f)) +
    (δ * Real.sqrt δ) • (g + δ • h)

theorem merge_eq (hd : 0 < δ) (a b c e f g h : Family d) :
    merge δ a b c e f g h = (Real.sqrt δ)⁻¹ •
      ((((((a + δ • b) + δ • δ • c) + δ • e) + δ • δ • f) + δ • δ • g) +
        δ • δ • δ • h) := by
  have hr := Real.sqrt_pos.mpr hd
  apply (smul_right_injective _ hr.ne')
  dsimp only
  rw [smul_inv_smul₀ hr.ne',merge,smul_add,smul_add,smul_inv_smul₀ hr.ne',
    smul_smul,← sq,Real.sq_sqrt hd.le,smul_smul,
    show Real.sqrt δ * (δ * Real.sqrt δ) = δ * δ by
      rw [mul_left_comm,← sq,Real.sq_sqrt hd.le]]
  module

theorem merge_sheet (hd : δ ∈ Ioc 0 1) (hp : 0 ≤ p.1) (hB : 0 ≤ B)
    {a b c e f g h : Family d}
    (hab : Sheet T J l δ p (10*B) (a + δ • b))
    (hc : Sheet T J l δ p (6*B) (δ • δ • c))
    (he : Sheet T J l δ p (5*B) (δ • e))
    (hf : Sheet T J l δ p (6*B) (δ • δ • f))
    (hg : Sheet T J l δ p (6*B) (δ • δ • g))
    (hh : Sheet T J l δ p (6*B) (δ • δ • h)) :
    Sheet T J l δ p (39*B*(Real.sqrt δ)⁻¹) (merge δ a b c e f g h) := by
  rw [merge_eq hd.1]
  have hs := ((((hab.add hc).add he).add hf).add hg).add (hh.small hp (by positivity) hd)
  exact (hs.scale (Real.sqrt δ)⁻¹).mono hp
    (le_of_eq (by rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt δ)⁻¹)]; ring))

theorem merge_realizes {a b c e f g h : SpaceTime d → Point d}
    {A B C E F G H : Family d} (ha : Realizes T U δ a A) (hb : Realizes T U δ b B)
    (hc : Realizes T U δ c C) (he : Realizes T U δ e E) (hf : Realizes T U δ f F)
    (hg : Realizes T U δ g G) (hh : Realizes T U δ h H) :
    Realizes T U δ (merge δ a b c e f g h) (merge δ A B C E F G H) :=
  ((ha.scale (Real.sqrt δ)⁻¹).add
    (((hb.add (hc.scale δ)).add (he.add (hf.scale δ))).scale (Real.sqrt δ))).add
      ((hg.add (hh.scale δ)).scale (δ * Real.sqrt δ))

end NavierStokes.BoundaryDirection.NormalLine
