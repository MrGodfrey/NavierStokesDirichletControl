module

public import NavierStokes.Spaces.HighWallTrace
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds for the tangential jets of a trace
-/

@[expose] public section

open Set Filter
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def CkBound (n : ℕ) (f : Point d → ℝ) (M : ℝ) : Prop :=
  ∀ j ≤ n, ∀ x ∈ closure D.carrier,
    ‖iteratedFDerivWithin ℝ j f (closure D.carrier) x‖ ≤ M

theorem wallDiff_bound (p : Fin d) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f, ContDiffOn ℝ ∞ f (closure D.carrier) →
      ∀ M : ℝ, 0 ≤ M → D.CkBound (n+1) f M → D.CkBound n (D.wallDiff p f) (B * M) := by
  have hs : ContDiffOn ℝ ∞ (D.wallAxis p) (closure D.carrier) :=
    (D.wallAxis_smooth p).contDiffOn
  choose b hb using fun i : ℕ => D.compact_closure.exists_bound_of_continuousOn
    (hs.continuousOn_iteratedFDerivWithin (m := i) (by simp) D.uniqueDiffOn_closure)
  let B := fun j : ℕ => ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * |b (j-i)|
  have hB (j : ℕ) : 0 ≤ B j := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨∑ j ∈ Finset.range (n+1), B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro f hf M hM h j hj x hx
  have hF : ContDiffOn ℝ ∞ (fderivWithin ℝ f (closure D.carrier)) (closure D.carrier) :=
    hf.fderivWithin D.uniqueDiffOn_closure (by simp)
  refine (norm_iteratedFDerivWithin_clm_apply hF hs D.uniqueDiffOn_closure hx
    (n := j) (by simp)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := B) (fun i _ => hB i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) hM)
  unfold B
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_iteratedFDerivWithin_fderivWithin D.uniqueDiffOn_closure hx,
    mul_right_comm _ |b (j-i)|]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (h (i+1) (by have := Finset.mem_range.mp hi; omega) x hx)
      (by positivity)) ((hb _ x hx).trans (le_abs_self _)) (norm_nonneg _) (by positivity)

theorem wallWord_bound (l : List (Fin d)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f, ContDiffOn ℝ ∞ f (closure D.carrier) →
      ∀ M : ℝ, 0 ≤ M → D.CkBound l.length f M →
        ∀ x ∈ closure D.carrier, ‖D.wallWord l f x‖ ≤ B * M := by
  induction l with
  | nil =>
    refine ⟨1,zero_le_one,?_⟩
    intro f hf M hM h x hx
    simpa [wallWord] using h 0 le_rfl x hx
  | cons i l ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨B,hB,hb⟩ := D.wallDiff_bound i l.length
    refine ⟨C * B,mul_nonneg hC hB,?_⟩
    intro f hf M hM h x hx
    rw [mul_assoc,wallWord]
    exact hc _ (wallDiff_smooth hf i) _ (mul_nonneg hB hM) (hb f hf M hM h) x hx

theorem wallJets_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ContDiffOn ℝ ∞ f (closure D.carrier) →
      ∀ M : ℝ, 0 ≤ M → (∀ j ≤ k, ∀ x ∈ closure D.carrier,
        ‖iteratedFDerivWithin ℝ j f (closure D.carrier) x‖ ≤ M) →
        ‖D.wallJets k f‖ ≤ C * M := by
  choose C hC hc using fun l : High.Words d k => D.wallWord_bound l.val
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun l _ => hC l)
  refine ⟨∑ l, C l,hn,?_⟩
  intro f hf M hM h
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hn hM)).mpr
  intro l
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hn hM)).mpr
  intro x
  rw [wallJets_apply hf]
  exact (hc l f hf M hM (fun j hj => h j (hj.trans l.property)) _
    (frontier_subset_closure x.property)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ l)) hM)

theorem wallWord_le_wallJets {f : Point d → ℝ} (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    {k : ℕ} (l : List (Fin d)) (hl : l.length ≤ k) {x : Point d} (hx : x ∈ frontier D.carrier) :
    ‖D.wallWord l f x‖ ≤ ‖D.wallJets k f‖ := by
  let m : High.Words d k := ⟨l,hl⟩
  rw [← wallJets_apply hf k m ⟨x,hx⟩]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_le_pi_norm _ _)

end NavierStokes.Domain
