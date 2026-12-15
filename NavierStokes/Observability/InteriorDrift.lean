module

public import NavierStokes.Observability.InteriorPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The local adjoint drift after a pressure shift

Set p = π − B·u. Then ∂ₜu − Δu + ∇p equals B·∇u − (∇B)ᵀu.
The spatial derivatives of u are transferred to a compactly supported
test field. The background need not be divergence free.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

/-- Component-first notation for a spatial field. -/
abbrev Components (d : ℕ) := Fin d → Point d → ℝ

variable {B u z T : Components d} {p : Point d → ℝ}

/-- Pairing after summing over components. -/
def vecPair (D : Domain d) (u z : Components d) := ∑ i, pair D (u i) (z i)

/-- Drift after absorbing ∇(B·u) into the pressure. -/
def drift (B u : Components d) : Components d :=
  fun i x => ∑ j, (B j x * dir j (u i) x - dir i (B j) x * u j x)

/-- The *negative* formal adjoint of the shifted drift. -/
def transfer (B z : Components d) : Components d :=
  fun i x => ∑ j, (dir j (fun y => B j y * z i y) x + dir j (B i) x * z j x)

theorem drift_smooth (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (i : Fin d) : ContDiff ℝ ∞ (drift B u i) :=
  ContDiff.sum fun j _ => ((hB j).mul (dir_smooth (hu i) j)).sub
    ((dir_smooth (hB j) i).mul (hu j))

theorem transfer_smooth (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (i : Fin d) : ContDiff ℝ ∞ (transfer B z i) :=
  ContDiff.sum fun j _ => (dir_smooth ((hB j).mul (hz i)) j).add
    ((dir_smooth (hB i) j).mul (hz j))

private theorem drift_pair [NeZero d] (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hs : ∀ i, tsupport (z i) ⊆ D.carrier) (i : Fin d) :
    pair D (z i) (drift B u i) =
      -(∑ j, pair D (u i) (dir j (fun x => B j x * z i x))) -
      ∑ j, pair D (u j) (fun x => dir i (B j) x * z i x) := by
  let g := fun j x => B j x * dir j (u i) x
  let h := fun j x => dir i (B j) x * u j x
  have hg (j) : ContDiff ℝ ∞ (g j) := (hB j).mul (dir_smooth (hu i) j)
  have hh (j) : ContDiff ℝ ∞ (h j) := (dir_smooth (hB j) i).mul (hu j)
  unfold drift
  erw [pair_sum D _ (hz i) (fun j => (hg j).sub (hh j)),← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold g h
  rw [pair_sub D (hz i) (hg j) (hh j),pair_mul D (z i) (B j),pair_comm D (dir j (u i)),
    pair_mul D (z i) (dir i (B j))]
  exact congrArg (fun a => a - pair D (u j) (fun x => dir i (B j) x * z i x))
    (pair_dir ((hB j).mul (hz i)) (hu i)
      (tsupport_mul_subset_right.trans (hs i)) j)

private theorem transfer_pair (D : Domain d) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hz : ∀ i, ContDiff ℝ ∞ (z i)) (i : Fin d) :
    pair D (u i) (transfer B z i) =
      (∑ j, pair D (u i) (dir j (fun x => B j x * z i x))) +
      ∑ j, pair D (u i) (fun x => dir j (B i) x * z j x) := by
  have hg (j) := dir_smooth (show ContDiff ℝ ∞ (fun x => B j x * z i x)
    from (hB j).mul (hz i)) j
  have hh (j) : ContDiff ℝ ∞ (fun x => dir j (B i) x * z j x) :=
    (dir_smooth (hB i) j).mul (hz j)
  unfold transfer
  erw [pair_sum D _ (hu i) (fun j => (hg j).add (hh j)),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => pair_add D (hu i) (hg j) (hh j)

theorem drift_transfer [NeZero d] (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hs : ∀ i, tsupport (z i) ⊆ D.carrier) :
    vecPair D z (drift B u) = -vecPair D u (transfer B z) := by
  simp only [vecPair,drift_pair hB hu hz hs,transfer_pair D hB hu hz,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  rw [neg_add,sub_eq_add_neg]
  congr 2
  exact Finset.sum_comm

end NavierStokes.Observability.Heat
