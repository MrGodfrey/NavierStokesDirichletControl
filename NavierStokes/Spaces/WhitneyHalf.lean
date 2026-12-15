module

public import NavierStokes.Spaces.WhitneyDerivative

/-! # Smooth extension from one side of a cylindrical domain -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Whitney.Side

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (S : Side E) (k : ℕ) {f : E → F}

def gradient (g : E → E →L[ℝ] F) (x : E) : E →L[ℝ] F :=
  (S.extension k g x).comp S.tangent + (S.extension (k+1) g x).comp S.normal

theorem extension_deriv (hc : HasCompactSupport f) (hf : ContDiffOn ℝ ∞ f S.lower)
    (x : E) : HasFDerivWithinAt (S.extension k f)
      (S.gradient k (fderivWithin ℝ f S.lower) x) S.carrier x := by
  let g := fderivWithin ℝ f S.lower
  have hd (y) (hy : y ∈ S.lower) : HasFDerivWithinAt f (g y) S.lower y :=
    (hf.differentiableOn (by simp) y hy).hasFDerivWithinAt
  have hl : HasFDerivWithinAt (S.extension k f) (S.gradient k g x) S.lower x := by
    by_cases hx : x ∈ S.lower
    · have he : S.gradient k g x = g x := by
        rw [gradient,S.extension_lower k g hx,S.extension_lower (k+1) g hx,tangent]
        ext v
        simp
      rw [he]
      exact (hd x hx).congr (S.extension_lower k f) (S.extension_lower k f hx)
    · exact .of_notMem_closure (by rwa [S.lower_closed.closure_eq])
  have hu : HasFDerivWithinAt (S.extension k f) (S.gradient k g x) S.upper x := by
    by_cases hx : x ∈ S.upper
    · rw [gradient,S.extension_upper k g hx,S.extension_upper (k+1) g hx]
      have hg := (hf.fderivWithin S.lower_unique (m := ∞) (by simp)).continuousOn
      exact (S.series_deriv_closed k hc (compact_fderivWithin hc _) hg hd hx).congr
        (S.extension_upper k f) (S.extension_upper k f hx)
    · exact .of_notMem_closure (by rwa [S.upper_closed.closure_eq])
  apply (hl.union hu).mono
  intro y hy
  rcases le_total (S.l y) S.c with h | h
  · exact Or.inl ⟨hy,h⟩
  · exact Or.inr ⟨hy,h⟩

theorem extension_finite (hc : HasCompactSupport f) (hf : ContDiffOn ℝ ∞ f S.lower)
    (n : ℕ) : ContDiffOn ℝ n (S.extension k f) S.carrier := by
  induction n generalizing F k with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x _ => (S.extension_deriv k hc hf x).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (uniqueDiffOn_convex S.convex S.inside)]
    refine ⟨by simp,_,?_,fun x _ => S.extension_deriv k hc hf x⟩
    have hg : ContDiffOn ℝ ∞ (fderivWithin ℝ f S.lower) S.lower :=
      hf.fderivWithin S.lower_unique (by simp)
    exact ((ih k (compact_fderivWithin hc _) hg).clm_comp contDiffOn_const).add
      ((ih (k+1) (compact_fderivWithin hc _) hg).clm_comp contDiffOn_const)

theorem extension_smooth (hc : HasCompactSupport f) (hf : ContDiffOn ℝ ∞ f S.lower) :
    ContDiffOn ℝ ∞ (S.extension k f) S.carrier :=
  contDiffOn_infty.mpr (S.extension_finite k hc hf)

end NavierStokes.Whitney.Side
