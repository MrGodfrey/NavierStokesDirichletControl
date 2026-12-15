module

public import NavierStokes.Layers.CollarWeight
import Mathlib.Tactic.Positivity

/-! # Bounds for weighted pullbacks using only the boundary jet -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {f : Point d → ℝ} {n k : ℕ} {M : ℝ}

def WallBound (D : Domain d) (k : ℕ) (f : Point d → ℝ) (M : ℝ) :=
  ∀ l : List (Fin d), l.length ≤ k → ∀ y ∈ frontier D.carrier, ‖D.wallWord l f y‖ ≤ M

theorem WallBound.mono (h : D.WallBound k f M) (hn : n ≤ k) : D.WallBound n f M :=
  fun l hl => h l (hl.trans hn)

theorem WallBound.diff (h : D.WallBound (n+1) f M) (i : Fin d) :
    D.WallBound n (D.wallDiff i f) M :=
  fun l hl => h (i::l) (by simpa using hl)

theorem WallBound.of_jets (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (hM : ‖D.wallJets k f‖ ≤ M) : D.WallBound k f M :=
  fun l hl _ hy => (D.wallWord_le_wallJets hf l hl hy).trans hM

namespace TubeWidth.Weight

variable {T : D.TubeWidth} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pull_bound (n : ℕ) (A : T.Weight E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Point d → ℝ, ContDiffOn ℝ ∞ f (closure D.carrier) →
      ∀ M : ℝ, 0 ≤ M → D.WallBound n f M → ∀ x : Point d,
      ‖iteratedFDeriv ℝ n (A.pull f) x‖ ≤ C * M := by
  induction n generalizing E with
  | zero =>
    obtain ⟨B,hB⟩ := T.core_compact.exists_bound_of_continuousOn A.global.continuous.continuousOn
    refine ⟨|B|,abs_nonneg _,?_⟩
    intro f _ M hM h x
    rw [norm_iteratedFDeriv_zero]
    by_cases hx : x ∈ T.core
    · rw [pull,norm_smul,mul_comm]
      exact mul_le_mul ((hB _ hx).trans (le_abs_self _))
        (h [] le_rfl _ (T.foot_mem (T.core_subset hx))) (norm_nonneg _) (abs_nonneg _)
    rw [A.pull_zero f hx,norm_zero]
    exact mul_nonneg (abs_nonneg _) hM
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih A.grad
    choose C hC hc using fun i => ih (A.tang i)
    refine ⟨B + ∑ i, C i,add_nonneg hB (Finset.sum_nonneg (fun i _ => hC i)),?_⟩
    intro f hf M hM h x
    let G := fun i => (A.tang i).pull (D.wallDiff i f)
    have hg (i) : ContDiff ℝ ∞ (G i) := (A.tang i).pull_smooth (wallDiff_smooth hf i)
    have hs : ContDiff ℝ ∞ (fun z => ∑ i, G i z) := ContDiff.sum fun i _ => hg i
    rw [← norm_iteratedFDeriv_fderiv,A.pull_deriv hf,
      iteratedFDeriv_add_apply ((A.grad.pull_smooth hf).contDiffAt.of_le (by simp))
        (hs.contDiffAt.of_le (by simp)),
      iteratedFDeriv_fun_sum_apply (f := G) (fun i _ => (hg i).contDiffAt.of_le (by simp)),
      add_mul,Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add (hb f hf M hM (h.mono (Nat.le_succ n)) x)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))
    intro i _
    exact hc i _ (wallDiff_smooth hf i) M hM (h.diff i) x

end TubeWidth.Weight
end NavierStokes.Domain
