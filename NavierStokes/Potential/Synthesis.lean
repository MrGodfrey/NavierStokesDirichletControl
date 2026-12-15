module

public import NavierStokes.Potential.SynthesisScale
import Mathlib.Tactic.Positivity

/-! # Synthesis of tangential gradients by separated frequencies -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {a b : ℝ}

/-- Real control fields and their integral temporal frequencies. The
amplitude estimate holds on the entire closed fluid domain. -/
structure SlipFamily (D : Domain d) (B : Set (Point d)) (I : Set ℝ) (κ : ℝ) where
  count : ℕ
  n : Fin count → ℕ
  positive : ∀ i, 0 < n i
  separated : ∀ i j, i < j → 4 * n i ≤ n j
  mode : Fin count → D.WallMode B I
  amplitude : ∀ i t, ∀ x ∈ closure D.carrier, ‖(mode i).U t x‖ / Real.sqrt (n i) ≤ κ

def SlipFamily.mean {I : Set ℝ} {κ : ℝ} (P : D.SlipFamily B I κ) : WallComponents d :=
  D.weightedSlip P.n P.mode

theorem split_separated {ι : Type*} [Fintype ι]
    (P : ι → D.WallMode B (Ioo a b)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ Q : D.SlipFamily B (Ioo a b) κ, ∀ i t,
      EqOn (D.unitSlips P i t) (Q.mean i t) (closure D.carrier) := by
  obtain ⟨C,hC⟩ := WallMode.bound P
  obtain ⟨M,hM⟩ := exists_nat_gt ((C/κ)^2)
  have hM' : 0 < M := by exact_mod_cast (lt_of_le_of_lt (sq_nonneg _) hM)
  have hp : 0 < Real.sqrt M := by positivity
  have he : C / Real.sqrt M ≤ κ :=
    (div_le_iff₀ hp).mpr ((div_le_iff₀' hκ).mp (Real.lt_sqrt_of_sq_lt hM).le)
  let J := Fintype.card (ι × Fin M)
  let e : Fin J ≃ ι × Fin M := (Fintype.equivFin _).symm
  let n := fun i : Fin J => 4 ^ i.val
  have hn (i) : 0 < n i := pow_pos (by decide) _
  have hsep (i j : Fin J) (h : i < j) : 4 * n i ≤ n j := by
    change 4 * 4 ^ i.val ≤ 4 ^ j.val
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (show i.val+1 ≤ j.val from h)
  exact ⟨⟨J,n,hn,hsep,splitModes P e n,splitModes_amplitude P e n hn hM' hC he⟩,
    fun i t _ hx => (splitModes_slip P e n hn hM' i t hx).symm⟩

/-- The synthesis lemma of §2.3, for the restriction of a smooth family
to the wall. The tangential and time orders can be chosen independently. -/
theorem synthesis [NeZero d] (hd : d < 5) (hB : D.IsInteriorControl B) (hab : a < b)
    {q : WallScalar d} (hq : D.ScalarFamily q) (hs : tsupport q ⊆ Ioo a b)
    (k j : ℕ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∃ P : D.SlipFamily B (Ioo a b) κ,
      D.WallClose (Icc a b) k j ρ P.mean (D.surfaceGrad q) := by
  obtain ⟨P,hP⟩ := finite_slips hd hB hab hq hs k j hρ
  obtain ⟨Q,hQ⟩ := split_separated P hκ
  exact ⟨Q,hP.trace_congr (unitSlips_smooth P) (weightedSlip_smooth Q.n Q.mode)
    (fun i t => (hQ i t).mono frontier_subset_closure)⟩

end NavierStokes.Domain
