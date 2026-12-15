module

public import NavierStokes.Potential.SynthesisTolerance
import Mathlib.Tactic.Positivity

/-! # A finite sum of actual slips approximates a prescribed surface gradient -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {a b : ℝ} {q H : WallScalar d} {B : Set (Point d)}

theorem ScalarFamily.sum {ι : Type*} (s : Finset ι) {F : ι → WallScalar d}
    (h : ∀ i, D.ScalarFamily (F i)) : D.ScalarFamily (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ScalarFamily.const D 0
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem ScalarFamily.gradSlip (h : D.ScalarFamily H) (i : Fin d) :
    D.ScalarFamily (D.slip (D.surfaceGrad H) i) :=
  slip_smooth (fun j => h.diff j) i

theorem ScalarFamily.pairSlip (h : D.ScalarFamily H) (N : ℝ) (i : Fin d) :
    D.ScalarFamily (D.pairSlip N H i) := by
  rw [Domain.pairSlip,Finset.sum_apply]
  exact ScalarFamily.sum _ (fun l =>
    ((h.phase (phase_pair D N l).hs N).gradSlip i).add
    ((h.phase (phase_pair D N l).hc N).gradSlip i))

theorem pairSlip_close (hd : d < 5) (h : D.ScalarFamily q) (hs : tsupport q ⊆ Ioo a b)
    (k j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : WallScalar d) (N : ℝ), D.ScalarFamily H ∧ tsupport H ⊆ Ioo a b ∧ 0 < N ∧
      D.WallClose (Icc a b) k j ε (D.pairSlip N H) (D.surfaceGrad q) := by
  obtain ⟨H,hH,hS,he⟩ := pairSlip_target hd h hs
  let N := fun n : ℕ => (n : ℝ)+1
  let c := fun n => (d : ℝ) * (N n)⁻¹ ^ 2
  have hp (n) : 0 < N n := by unfold N; positivity
  have ht : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa [c] using (((tendsto_inv_atTop_zero.comp ht).pow 2).const_mul (d : ℝ))
  have hl (i) : D.WallLimit (Icc a b) k j (fun n => D.pairSlip (N n) H i)
      (D.surfaceGrad q i) := by
    have hq := WallLimit.const (D := D) (I := Icc a b) (k := k) (j := j) (h.diff i)
    have hr := WallLimit.vanish (k := k) (j := j) (hH.gradSlip i) (isCompact_Icc (a := a) (b := b)) hc
    refine (hq.add hr).trace_congr (h.diff i) (fun n => hH.pairSlip _ i) ?_ ?_
    · intro t x _
      exact add_zero _
    · intro n t x hx
      exact (he (N n) (hp n).ne' i t x hx).symm
  obtain ⟨n,hn⟩ := (WallLimit.close (U := fun n => D.pairSlip (N n) H) hl hε).exists
  exact ⟨H,N n,hH,hS,hp n,hn⟩

def unitSlips (D : Domain d) {ι : Type*} [Fintype ι] {I : Set ℝ}
    (P : ι → D.WallMode B I) : WallComponents d :=
  ∑ i, D.slip (P i).components

theorem pairSlip_runge [NeZero d] (hB : D.IsInteriorControl B) (hab : a < b)
    (hH : D.ScalarFamily H) (hS : tsupport H ⊆ Ioo a b)
    (N : ℝ) (k j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Fin d ⊕ Fin d → D.WallMode B (Ioo a b),
      D.WallClose (Icc a b) k j ε (D.unitSlips P) (D.pairSlip N H) := by
  choose P hP using fun l : Fin d =>
    slip_runge hB hab (hH.phase (phase_pair D N l).hs N)
      ((phasePotential_support _ _ _).trans hS) k j
  choose Q hQ using fun l : Fin d =>
    slip_runge hB hab (hH.phase (phase_pair D N l).hc N)
      ((phasePotential_support _ _ _).trans hS) k j
  let R := fun n => Sum.elim (fun l => P l n) (fun l => Q l n)
  have hl (i) : D.WallLimit (Icc a b) k j (fun n => D.unitSlips (R n) i)
      (D.pairSlip N H i) := by
    have hu (n) : D.unitSlips (R n) i =
        ∑ l, (D.slip (P l n).components i + D.slip (Q l n).components i) := by
      rw [unitSlips,Fintype.sum_sum_type,Finset.sum_add_distrib,Pi.add_apply,
        Finset.sum_apply,Finset.sum_apply]
      rfl
    simp_rw [hu,pairSlip,Finset.sum_apply]
    exact WallLimit.sum Finset.univ (u := fun l => D.phaseSlip N (phaseSin N l) H i +
      D.phaseSlip N (phaseCos N l) H i)
      (U := fun l n => D.slip (P l n).components i + D.slip (Q l n).components i)
      (fun l => (hP l i).add (hQ l i))
  obtain ⟨n,hn⟩ := (WallLimit.close (U := fun n => D.unitSlips (R n)) hl hε).exists
  exact ⟨R n,hn⟩

theorem finite_slips [NeZero d] (hd : d < 5) (hB : D.IsInteriorControl B) (hab : a < b)
    (h : D.ScalarFamily q) (hs : tsupport q ⊆ Ioo a b)
    (k j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Fin d ⊕ Fin d → D.WallMode B (Ioo a b),
      D.WallClose (Icc a b) k j ε (D.unitSlips P) (D.surfaceGrad q) := by
  obtain ⟨H,N,hH,hS,_,hc⟩ := pairSlip_close hd h hs k j (half_pos hε)
  obtain ⟨P,hP⟩ := pairSlip_runge hB hab hH hS N k j (half_pos hε)
  exact ⟨P,by simpa only [add_halves] using hP.trans hc⟩

end NavierStokes.Domain
