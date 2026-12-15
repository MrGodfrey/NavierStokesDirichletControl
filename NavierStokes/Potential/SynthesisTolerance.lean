module

public import NavierStokes.Potential.SynthesisAmplitude
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Simultaneous control of the mixed time and space derivatives -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

open Synthesis

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {k j : ℕ}
  {f g : WallScalar d} {F : ℕ → WallScalar d} {u v w : WallComponents d}
  {ε δ : ℝ}

/-- Coordinatewise tolerance for every tangential word of length at most k
and every time derivative of order at most j, uniformly on the wall. -/
def WallClose (D : Domain d) (I : Set ℝ) (k j : ℕ) (ε : ℝ)
    (u v : WallComponents d) : Prop :=
  ∀ i, ∀ l : List (Fin d), l.length ≤ k → ∀ m ≤ j, ∀ t ∈ I,
    dist (iteratedDeriv m (D.traceWord l (u i)) t)
      (iteratedDeriv m (D.traceWord l (v i)) t) < ε

theorem WallClose.trans (h : D.WallClose I k j ε u v) (h' : D.WallClose I k j δ v w) :
    D.WallClose I k j (ε+δ) u w := by
  intro i l hl m hm t ht
  exact lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add
    (h i l hl m hm t ht) (h' i l hl m hm t ht))

theorem WallClose.trace_congr (h : D.WallClose I k j ε u v)
    (hu : ∀ i, D.ScalarFamily (u i)) (hw : ∀ i, D.ScalarFamily (w i))
    (he : ∀ i t, EqOn (u i t) (w i t) (frontier D.carrier)) : D.WallClose I k j ε w v := by
  intro i l hl m hm t ht
  have e : D.traceWord l (u i) = D.traceWord l (w i) := by
    funext s
    unfold traceWord
    rw [wallJets_congr ((hu i).spatial s) ((hw i).spatial s) (he i s)]
  rw [← e]
  exact h i l hl m hm t ht

theorem WallLimit.close {U : ℕ → WallComponents d}
    (h : ∀ i, D.WallLimit I k j (fun n => U n i) (u i)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, D.WallClose I k j ε (U n) u := by
  have H : ∀ᶠ n in atTop, ∀ i, ∀ l : High.Words d k, ∀ m : Fin (j+1), ∀ t ∈ I,
      dist (iteratedDeriv m.val (D.traceWord l.val (u i)) t)
        (iteratedDeriv m.val (D.traceWord l.val (U n i)) t) < ε := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => eventually_all.mpr fun m => ?_
    exact Metric.tendstoUniformlyOn_iff.mp
      (((h i).conv _ l.property).conv _ (Nat.le_of_lt_succ m.isLt)) ε hε
  filter_upwards [H] with n hn
  intro i l hl m hm t ht
  rw [dist_comm]
  exact hn i ⟨l,hl⟩ ⟨m,Nat.lt_succ_of_le hm⟩ t ht

theorem WallLimit.vanish (h : D.ScalarFamily f) (hc : IsCompact I)
    {c : ℕ → ℝ} (ht : Tendsto c atTop (𝓝 0)) :
    D.WallLimit I k j (fun n => c n • f) 0 := by
  have hs (a : ℝ) : D.ScalarFamily (a • f) := h.smooth.const_smul a
  have hz : D.ScalarFamily 0 := ScalarFamily.const D 0
  refine ⟨hz,fun n => hs _,?_⟩
  intro l _
  let u := D.traceWord l f
  have hu : ContDiff ℝ ∞ u :=
    contDiff_pi.mp (h.jets_smooth l.length) ⟨l,Nat.le_refl l.length⟩
  have he (a : ℝ) : D.traceWord l (a • f) = a • u := by
    funext t
    rw [traceWord,Pi.smul_apply,wallJets_smul (h.spatial t)]
    rfl
  have he₀ : D.traceWord l 0 = 0 := by
    funext t
    simp [traceWord,D.wallJets_zero]
  simp_rw [he,he₀]
  refine ⟨contDiff_const,fun n => hu.const_smul (c n),?_⟩
  intro m _
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (hu.continuous_iteratedDeriv m (by simp)).continuousOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hb : Tendsto (fun n => ‖c n‖ * C) atTop (𝓝 0) := by simpa using ht.norm.mul_const C
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
  intro t ht'
  rw [iteratedDeriv_const_smul (hu.of_le (by simp)).contDiffAt,
    iteratedDeriv_const_zero,dist_zero_left,norm_smul]
  exact (mul_le_mul_of_nonneg_left (hC t ht') (norm_nonneg _)).trans_lt hn

end NavierStokes.Domain
