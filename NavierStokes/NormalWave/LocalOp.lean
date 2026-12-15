module

public import NavierStokes.NormalWave.Eikonal
import Mathlib.Tactic.Ring

/-!
# Finite differential operators on an amplitude

Only spatial derivatives occur. This allows slow-time derivatives of
the amplitude to be estimated in the same seminorms.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

abbrev Operator (d : ℕ) := Scalar d → Scalar d

inductive LocalOp (S : Set (Point d)) : Operator d → Prop
  | input : LocalOp S (fun u => u)
  | zero : LocalOp S (fun _ _ => 0)
  | add {A B} : LocalOp S A → LocalOp S B → LocalOp S (fun u x => A u x + B u x)
  | mul {A c} : Smooth S c → LocalOp S A → LocalOp S (fun u x => c x * A u x)
  | diff {A} (i : Fin d) : LocalOp S A → LocalOp S (fun u => part i (A u))

namespace LocalOp

variable {S : Set (Point d)} {A B : Operator d} {p r : Scalar d}

theorem smooth (hA : LocalOp S A) :
    ∀ᶠ x in 𝓝ˢ S, ∀ u : Scalar d, ContDiffAt ℝ ∞ u x → ContDiffAt ℝ ∞ (A u) x := by
  induction hA with
  | input => exact Eventually.of_forall fun _ _ h => h
  | zero => exact Eventually.of_forall fun _ _ _ => contDiffAt_const
  | add _ _ ih ik =>
    filter_upwards [ih,ik] with x hx hy u hu
    exact (hx u hu).add (hy u hu)
  | mul hc _ ih =>
    filter_upwards [hc,ih] with x hx hy u hu
    exact hx.mul (hy u hu)
  | diff i _ ih =>
    filter_upwards [ih] with x hx u hu
    exact part_smooth (hx u hu) i

theorem sum {ι : Type*} {F : ι → Operator d} (s : Finset ι) (h : ∀ i, LocalOp S (F i)) :
    LocalOp S (fun u x => ∑ i ∈ s, F i u x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (S := S))
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem sub (hA : LocalOp S A) (hB : LocalOp S B) :
    LocalOp S (fun u x => A u x - B u x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hA.add
    (mul (c := fun _ => -1) (Eventually.of_forall fun _ => contDiffAt_const) hB)

theorem laplace (hA : LocalOp S A) : LocalOp S (fun u => lap (A u)) :=
  sum (F := fun i u => part i (part i (A u))) _ (fun i => diff i (diff i hA))

theorem drift (hp : Smooth S p) (hA : LocalOp S A) :
    LocalOp S (fun u => transport p (A u)) := by
  have hP : LocalOp S (fun u => pair p (A u)) :=
    sum (F := fun i u x => part i p x * part i (A u) x) _ (fun i =>
      mul (hp.mono fun _ hx => part_smooth hx i) (diff i hA))
  exact add (mul (c := fun _ => 2) (Eventually.of_forall fun _ => contDiffAt_const) hP)
    (mul (c := lap p) (hp.mono fun _ hx => lap_smooth hx) hA)

theorem correction (hp : Smooth S p) (hr : Smooth S r)
    (h : ∀ᶠ x in 𝓝ˢ S, pair p r x ≠ 0) (k : ℕ) (hA : LocalOp S A) :
    LocalOp S (fun u => cancel p r (A u) k) := by
  have hc := cancel_smooth (v := fun _ => 1) hp hr (Eventually.of_forall fun _ => contDiffAt_const)
    h k
  have he : (fun u => cancel p r (A u) k) =
      fun u x => cancel p r (fun _ => 1) k x * A u x := by
    funext u x
    unfold cancel
    ring
  rw [he]
  exact mul hc hA

end LocalOp

end NavierStokes.NormalWave
