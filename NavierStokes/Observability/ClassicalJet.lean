module

public import NavierStokes.Observability.PressureTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Classical derivative bounds and the finite Sobolev graph

Identify the squared L² bounds on all ordered spatial derivatives of
a smooth representative with the maximum norm used by the finite
Sobolev graph. This makes products with smooth coefficients available
without choosing representatives of abstract Sobolev elements.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

open Domain Domain.High Stress

variable {k n : ℕ} {C M : ℝ} {f g : Point d → ℝ}

/-- Ordered classical derivatives in the order used by High.word. -/
def dirs (f : Point d → ℝ) : List (Fin d) → Point d → ℝ
  | [] => f
  | i :: l => dir i (dirs f l)

theorem dirs_snoc (f : Point d → ℝ) (l : List (Fin d)) (i : Fin d) :
    dirs f (l ++ [i]) = dirs (dir i f) l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.cons_append,dirs,dirs,ih]

theorem dirs_word (a : Coeff d) (l : List (Fin d)) :
    dirs a.val l = (smoothWord a l).val := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [dirs,ih]; rfl

theorem dirs_smooth (hf : ContDiff ℝ ∞ f) (l : List (Fin d)) :
    ContDiff ℝ ∞ (dirs f l) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact dir_smooth ih i

/-- The constant is a bound on the *squared* norm. -/
structure L2Jet (D : Domain d) (k : ℕ) (C : ℝ) (f : Point d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  le : ∀ l : List (Fin d), l.length ≤ k → (∫ x, (dirs f l x)^2 ∂D.bulk) ≤ C

namespace L2Jet

theorem of_rep {z : D.sobolev k} (hf : ContDiff ℝ ∞ f)
    (hz : ⇑(D.sobolevEmbed k z) =ᵐ[D.bulk] f) (h : ‖z‖^2 ≤ C) :
    L2Jet D k C f := by
  refine ⟨hf,fun l hl => ?_⟩
  let a : Coeff d := ⟨f,hf⟩
  have he := sobolev_bulk_word a hz l hl
  simp only [← dirs_word,Real.norm_eq_abs,sq_abs] at he
  exact he.trans h

theorem base (h : L2Jet D k C f) : (∫ x, (f x)^2 ∂D.bulk) ≤ C :=
  h.le [] (Nat.zero_le _)

theorem nonneg (h : L2Jet D k C f) : 0 ≤ C :=
  (integral_nonneg fun _ => sq_nonneg _).trans h.base

theorem rep (h : L2Jet D k C f) :
    ∃ z : D.sobolev k, ⇑(D.sobolevEmbed k z) =ᵐ[D.bulk] f ∧ ‖z‖^2 ≤ C := by
  have hi := D.continuous_mem_bulk h.smooth.continuous
  obtain ⟨z,hz⟩ := (D.sobolev_range k _).mpr
    (reg_of_all (hasAllGrad_of_smooth h.smooth hi.coeFn_toLp) k)
  have hf : ⇑(D.sobolevEmbed k z) =ᵐ[D.bulk] f := by rw [hz]; exact hi.coeFn_toLp
  refine ⟨z,hf,?_⟩
  change ‖z.val‖^2 ≤ C
  rw [← Real.le_sqrt (norm_nonneg _) h.nonneg,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro l
  let a : Coeff d := ⟨f,h.smooth⟩
  have he := D.smoothWord_ae a l.val hf (D.sobolev_word k z l)
  rw [← dirs_word] at he
  apply Real.le_sqrt_of_sq_le
  rw [l2_norm_sq]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.le l.val l.property)
  filter_upwards [he] with x hx
  rw [hx,Real.norm_eq_abs,sq_abs]

theorem mono (h : L2Jet D k C f) (hn : n ≤ k) (hC : C ≤ M) : L2Jet D n M f :=
  ⟨h.smooth,fun l hl => (h.le l (hl.trans hn)).trans hC⟩

theorem diff (h : L2Jet D (k+1) C f) (i : Fin d) : L2Jet D k C (dir i f) := by
  refine ⟨dir_smooth h.smooth i,fun l hl => ?_⟩
  rw [← dirs_snoc]
  exact h.le _ (by simpa using Nat.succ_le_succ hl)

theorem succ (hf : ContDiff ℝ ∞ f) (hb : (∫ x, (f x)^2 ∂D.bulk) ≤ C)
    (hd : ∀ i, L2Jet D k C (dir i f)) : L2Jet D (k+1) C f := by
  refine ⟨hf,fun l hl => ?_⟩
  cases l using List.reverseRecOn with
  | nil => exact hb
  | append_singleton l i =>
    rw [dirs_snoc]
    exact (hd i).le _ (by simpa using hl)

end L2Jet

end NavierStokes.Observability.Heat
