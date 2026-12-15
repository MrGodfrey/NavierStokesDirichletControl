module

public import NavierStokes.Observability.JetProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates over a family of space-time slices

The index can record any collection of admissible times, background
segments and solutions. A single multiplicative constant is shared by
all indices. No compactness or boundedness of the index set is assumed.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {ι : Type*} {k n : ℕ} {K : ι → ℝ} {f g : ι → Point d → ℝ}

/-- A spatial coefficient with uniform derivatives on the domain. -/
def UniformCoeff (D : Domain d) (k : ℕ) (g : ι → Point d → ℝ) : Prop :=
  ∃ M : ℝ, ∀ a, CoeffJet D k M (g a)

/-- Quantitative control by the supplied energy K. -/
def UniformJet (D : Domain d) (k : ℕ) (K : ι → ℝ) (f : ι → Point d → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, L2Jet D k (C*K a) (f a)

theorem UniformCoeff.lower (h : UniformCoeff D k g) (hn : n ≤ k) :
    UniformCoeff D n g := by
  obtain ⟨M,h⟩ := h
  exact ⟨M,fun a => ⟨(h a).smooth,fun l hl => (h a).le l (hl.trans hn)⟩⟩

theorem UniformCoeff.diff (h : UniformCoeff D (k+1) g) (i : Fin d) :
    UniformCoeff D k (fun a => dir i (g a)) := by
  obtain ⟨M,h⟩ := h
  exact ⟨M,fun a => (h a).diff i⟩

namespace UniformJet

theorem smooth (h : UniformJet D k K f) (a : ι) : ContDiff ℝ ∞ (f a) := by
  obtain ⟨_,_,h⟩ := h
  exact (h a).smooth

theorem lower (h : UniformJet D k K f) (hn : n ≤ k) : UniformJet D n K f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun a => (h a).mono hn le_rfl⟩

theorem base (h : UniformJet D k K f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, (∫ x, f a x ^ 2 ∂D.bulk) ≤ C * K a := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun a => (h a).base⟩

theorem diff (h : UniformJet D (k+1) K f) (i : Fin d) :
    UniformJet D k K (fun a => dir i (f a)) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun a => (h a).diff i⟩

theorem add (h : UniformJet D k K f) (h' : UniformJet D k K g) :
    UniformJet D k K (fun a x => f a x + g a x) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨M,hM,h'⟩ := h'
  refine ⟨2*(C+M),by positivity,fun a => ?_⟩
  exact ((h a).add (h' a)).mono le_rfl (by exact le_of_eq (by ring))

theorem neg (h : UniformJet D k K f) :
    UniformJet D k K (fun a x => -f a x) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun a => (h a).neg⟩

theorem sub (h : UniformJet D k K f) (h' : UniformJet D k K g) :
    UniformJet D k K (fun a x => f a x - g a x) := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

theorem multiply (h : UniformJet D k K f) (h' : UniformCoeff D k g) :
    UniformJet D k K (fun a x => g a x * f a x) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨M,h'⟩ := h'
  refine ⟨4^k*M^2*C,by positivity,fun a => ?_⟩
  rw [mul_assoc _ C]
  exact (h a).multiply (h' a)

theorem zero (D : Domain d) (k : ℕ) (K : ι → ℝ) :
    UniformJet D k K (fun _ _ => 0) := by
  refine ⟨0,le_rfl,fun a => ?_⟩
  rw [zero_mul]
  exact L2Jet.zero D k

theorem sum {α : Type*} (s : Finset α) {u : α → ι → Point d → ℝ}
    (h : ∀ i, UniformJet D k K (u i)) :
    UniformJet D k K (fun a x => ∑ i ∈ s, u i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem wall [NeZero d] (h : UniformJet D 3 K f) {η : Point d → ℝ}
    (hη : ContDiff ℝ ∞ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, wallError D η (f a) ≤ C * K a := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨M,hM,h'⟩ := wallError_le D hη
  refine ⟨M*C,by positivity,fun a => ?_⟩
  obtain ⟨z,hz,hz'⟩ := (h a).rep
  rw [mul_assoc]
  exact (h' (h a).smooth hz).trans (mul_le_mul_of_nonneg_left hz' hM)

end UniformJet

end NavierStokes.Observability.Heat
