module

public import NavierStokes.Three.ExteriorJet
public import NavierStokes.BoundaryLocal.DriftJet
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


open Linear Linear.Smoothing Stress.Smooth Stress.Line

theorem safe_root (A : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x ∈ Icc 1 A, φ x ^ 2 = x := by
  obtain ⟨K,_,_,hs,χ,hχ,he⟩ := Smooth.cutoff (K := Icc 1 A) isCompact_Icc
    (isOpen_Ioi (a := (0:ℝ))) (fun _ hx => zero_lt_one.trans_le hx.1)
  let g := fun x => χ.val x ^ 2 * x + (1 - χ.val x)^2
  have hg : ContDiff ℝ ∞ g := (((regular χ).pow 2).mul contDiff_id).add
    ((contDiff_const.sub (regular χ)).pow 2)
  have hp (x : ℝ) : g x ≠ 0 := by
    by_cases hx : χ.val x = 0
    · simp [g,hx]
    have hh : 0 < x := hs (hχ (subset_tsupport _ hx))
    exact (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hx) hh) (sq_nonneg _)).ne'
  refine ⟨_,hg.sqrt hp,fun x hx => ?_⟩
  have hu : χ.val x = 1 := he x hx
  simp [g,hu,Real.sq_sqrt (zero_le_one.trans hx.1)]

theorem root_jet (A : ℝ) (hA : 0 ≤ A) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ∈ Icc 1 A, φ x ^ 2 = x) ∧
      ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → (∀ x, 1 ≤ f x) → (∀ t, JetBound k f t A) →
        ∀ t, JetBound k (φ ∘ f) t B := by
  obtain ⟨φ,hφ,he⟩ := safe_root A
  obtain ⟨C,hC,hc⟩ := JetBound.compact hφ (isCompact_Icc (a := 1) (b := A)) k
  let B := fun j : ℕ => (j.factorial : ℝ) * C * (A+1)^j
  have hb (j) : 0 ≤ B j := by unfold B; positivity
  refine ⟨∑ j ∈ Finset.range (k+1), B j,Finset.sum_nonneg (fun j _ => hb j),φ,hφ,he,?_⟩
  intro f hf hl hu t j hj
  apply le_trans _ (Finset.single_le_sum (f := B) (s := Finset.range (k+1))
    (fun j _ => hb j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have ht : f t ∈ Icc 1 A := ⟨hl t,(le_abs_self _).trans (hu t).base⟩
  apply norm_iteratedFDeriv_comp_le hφ hf (by simp) t ((hc _ ht).lower hj)
  intro i hi hi'
  exact (hu t i (hi'.trans hj)).trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (by linarith) (by omega)))

theorem jet_const {k : ℕ} (a t : ℝ) : JetBound k (fun _ => a) t |a| := by
  intro j _
  by_cases h : j = 0
  · rw [h,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
  simp [iteratedFDeriv_const_of_ne h]

theorem jet_product {k : ℕ} {f g : ℝ → ℝ} {t A B : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : JetBound k f t A) (hb : JetBound k g t B) :
    JetBound k (fun s => f s * g s) t (2^k*A*B) := by
  have he := ha.bilinear hb hf.contDiffOn hg.contDiffOn isOpen_univ (mem_univ _)
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
  exact he.mono (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (by positivity) ha.nonneg) hb.nonneg)
    ContinuousLinearMap.opNorm_lsmul_le)

end NavierStokes.Three
