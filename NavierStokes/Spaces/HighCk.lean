module

public import NavierStokes.Spaces.HighSmooth
import NavierStokes.Spaces.SobolevInequality
import Mathlib.Tactic.Positivity

/-!
# Cᵏ estimates for Sobolev towers

For every k, the k-th Fréchet derivative on the closure is bounded
by a constant times the maximum of the L² norms through order k+d.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {g : List (Fin d) → D.Bulk ℝ}

theorem HighGrid.control_bound (D : Domain d) (n : ℕ) (χ : Cutoff d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : List (Fin d) → D.Bulk ℝ) (l : List (Fin d)) (M : ℝ),
      (∀ m : List (Fin d), m.length ≤ l.length + n → ‖g m‖ ≤ M) →
      control D n χ l g ≤ C * M := by
  induction n generalizing χ with
  | zero =>
    refine ⟨‖χ.act D (E := ℝ)‖ * (D.bulk univ ^ (1 / (2:ℝ))).toReal,by positivity,?_⟩
    intro g l M h
    rw [control,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (((χ.act D).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h l le_rfl) (norm_nonneg _))) ENNReal.toReal_nonneg
  | succ n ih =>
    choose C hC hb using ih
    refine ⟨∑ i, (C χ + C (χ.deriv i)),Finset.sum_nonneg
      (fun _ _ => add_nonneg (hC _) (hC _)),?_⟩
    intro g l M h
    rw [control,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [add_mul]
    exact add_le_add (hb χ g (i::l) M (fun m hm => h _ (by simp only [List.length_cons] at hm; omega)))
      (hb (χ.deriv i) g l M (fun m hm => h _ (by omega)))

variable [NeZero d]

theorem highRep_value_bound (D : Domain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : List (Fin d) → D.Bulk ℝ), D.GradTower g →
      ∀ (l : List (Fin d)) (M : ℝ),
      (∀ m : List (Fin d), m.length ≤ l.length + d → ‖g m‖ ≤ M) →
      ∀ x ∈ closure D.carrier, ‖D.highRep (g l) x‖ ≤ C * M := by
  obtain ⟨s,hs⟩ := D.high_bound
  choose C hC hb using HighGrid.control_bound D d
  refine ⟨∑ χ ∈ s, C χ,Finset.sum_nonneg fun _ _ => hC _,?_⟩
  intro g hg l M h x hx
  refine ((hs g hg l).2 x hx).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun χ _ => hb χ g l M h

theorem GradTower.iterated_bound_step (hg : D.GradTower g) (l : List (Fin d))
    (k : ℕ) {x : Point d} (hx : x ∈ closure D.carrier) :
    ‖iteratedFDerivWithin ℝ (k+1) (D.highRep (g l)) (closure D.carrier) x‖ ≤
      ∑ i, ‖iteratedFDerivWithin ℝ k (D.highRep (g (i::l))) (closure D.carrier) x‖ := by
  rw [← norm_iteratedFDerivWithin_fderivWithin D.uniqueDiffOn_closure hx]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  refine (opNorm_le_sum_axis _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  let A := ContinuousLinearMap.apply ℝ ℝ (axis i)
  let F := fderivWithin ℝ (D.highRep (g l)) (closure D.carrier)
  have he : EqOn (D.highRep (g (i::l))) (A ∘ F) (closure D.carrier) :=
    fun y hy => (hg.highRep_axis l hy i).symm
  have hs : ContDiffOn ℝ ∞ F (closure D.carrier) :=
    (hg.highRep_smoothOn l).fderivWithin D.uniqueDiffOn_closure (by simp)
  rw [iteratedFDerivWithin_congr he hx,
    A.iteratedFDerivWithin_comp_left (hs x hx) D.uniqueDiffOn_closure hx (by simp)]
  exact ContinuousMultilinearMap.le_opNorm
    (A.compContinuousMultilinearMap (iteratedFDerivWithin ℝ k F (closure D.carrier) x)) v

theorem highRep_iterated_bound (D : Domain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : List (Fin d) → D.Bulk ℝ), D.GradTower g →
      ∀ (l : List (Fin d)) (k : ℕ) (M : ℝ),
      (∀ m : List (Fin d), m.length ≤ l.length + k + d → ‖g m‖ ≤ M) →
      ∀ x ∈ closure D.carrier,
        ‖iteratedFDerivWithin ℝ k (D.highRep (g l)) (closure D.carrier) x‖ ≤
          (d:ℝ)^k * (C * M) := by
  obtain ⟨C,hC,hb⟩ := D.highRep_value_bound
  refine ⟨C,hC,?_⟩
  intro g hg l k M h x hx
  induction k generalizing l with
  | zero =>
    rw [norm_iteratedFDerivWithin_zero,pow_zero,one_mul]
    exact hb g hg l M h x hx
  | succ k ih =>
    refine (hg.iterated_bound_step l k hx).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, (d:ℝ)^k * (C * M) :=
        Finset.sum_le_sum fun i _ => ih (i::l)
          (fun m hm => h _ (by simp only [List.length_cons] at hm; omega))
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ',mul_assoc]

end NavierStokes.Domain
