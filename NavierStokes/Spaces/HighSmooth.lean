module

public import NavierStokes.Spaces.HighClosure

/-!
# Sobolev regularity of all orders up to the wall

The essential-limit representatives form a smooth tower on the closed
fluid domain, with the prescribed weak derivatives at each level.
-/

@[expose] public section

open Set MeasureTheory Function
open scoped ContDiff

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] {D : Domain d}
  {g : List (Fin d) → D.Bulk ℝ} {u : D.Bulk ℝ}

theorem GradTower.highRep_hasFDerivWithinAt (hg : D.GradTower g)
    (l : List (Fin d)) {x : Point d} (hx : x ∈ closure D.carrier) :
    HasFDerivWithinAt (D.highRep (g l)) (towerDiff (D.highRep ∘ g) l x)
      (closure D.carrier) x :=
  hasFDerivWithinAt_closure hx (hg.highRep_continuousOn l)
    (towerDiff_continuousOn (f := D.highRep ∘ g) hg.highRep_continuousOn l)
    (fun _ hy => hg.highRep_hasFDerivAt l hy)

theorem GradTower.highRep_fderivWithin (hg : D.GradTower g)
    (l : List (Fin d)) {x : Point d} (hx : x ∈ closure D.carrier) :
    fderivWithin ℝ (D.highRep (g l)) (closure D.carrier) x = towerDiff (D.highRep ∘ g) l x :=
  (hg.highRep_hasFDerivWithinAt l hx).fderivWithin (D.uniqueDiffOn_closure _ hx)

theorem GradTower.highRep_axis (hg : D.GradTower g)
    (l : List (Fin d)) {x : Point d} (hx : x ∈ closure D.carrier) (i : Fin d) :
    fderivWithin ℝ (D.highRep (g l)) (closure D.carrier) x (axis i) =
      D.highRep (g (i::l)) x := by
  rw [hg.highRep_fderivWithin l hx,towerDiff_axis]
  rfl

theorem GradTower.highRep_smoothOn (hg : D.GradTower g) (l : List (Fin d)) :
    ContDiffOn ℝ ∞ (D.highRep (g l)) (closure D.carrier) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing l with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hg.highRep_continuousOn l
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin D.uniqueDiffOn_closure]
    refine ⟨fun _ hx => (hg.highRep_hasFDerivWithinAt l hx).differentiableWithinAt,
      by simp,?_⟩
    have h : ContDiffOn ℝ n (towerDiff (D.highRep ∘ g) l) (closure D.carrier) := by
      unfold towerDiff
      exact ContDiffOn.sum fun i _ => (ih (i::l)).smul contDiffOn_const
    exact h.congr fun x hx => hg.highRep_fderivWithin l hx

theorem GradTower.exists_smoothOn (hg : D.GradTower g) :
    ∃ F : List (Fin d) → Point d → ℝ, ∀ l,
      ContDiffOn ℝ ∞ (F l) (closure D.carrier) ∧ F l =ᵐ[D.bulk] g l ∧
      ∀ x ∈ closure D.carrier, ∀ i,
        fderivWithin ℝ (F l) (closure D.carrier) x (axis i) = F (i :: l) x :=
  ⟨D.highRep ∘ g, fun l => ⟨hg.highRep_smoothOn l,hg.highRep_ae l,
    fun _ hx => hg.highRep_axis l hx⟩⟩

theorem HasAllGrad.highRep_smoothOn (hu : D.HasAllGrad u) :
    ContDiffOn ℝ ∞ (D.highRep u) (closure D.carrier) ∧ D.highRep u =ᵐ[D.bulk] u := by
  obtain ⟨g,rfl,hg⟩ := hu
  exact ⟨hg.highRep_smoothOn [],hg.highRep_ae []⟩

end NavierStokes.Domain
