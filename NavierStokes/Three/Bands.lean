module

public import NavierStokes.Three.Fixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed frequency cutoff and derivative bounds for shifted phases. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

variable {C : ℝ}

theorem factor_full {ν : ℝ} (hC : 1 ≤ C) (hν : |ν| ≤ C) (θ : ℝ) (k : ℕ) :
    Full k (factor ν θ).val (C^k) := by
  let L := ν • ContinuousLinearMap.fst ℝ ℝ (Point 3)
  let F := fun t => Real.cos (t+θ)
  have hF : ContDiff ℝ ∞ F := Real.contDiff_cos.comp (contDiff_id.add contDiff_const)
  have hL : ‖L‖ ≤ C := by
    refine L.opNorm_le_bound (by positivity) fun z => ?_
    change ‖ν * z.1‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul hν (norm_fst_le _) (norm_nonneg _) (by positivity)
  have he : (factor ν θ).val = F ∘ L := rfl
  rw [he]
  intro z j hj
  rw [L.iteratedFDeriv_comp_right hF z (by simp : (j : ℕ∞ω) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hf : ‖iteratedFDeriv ℝ j F (L z)‖ ≤ 1 := by
    unfold F
    rw [iteratedFDeriv_comp_add_right]
    exact Smoothing.cos_le _ _
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) hf).trans ?_
  simpa using (pow_le_pow_left₀ (norm_nonneg L) hL j).trans (pow_le_pow_right₀ hC hj)

structure Bands (n : ι → ℕ) (l : J → ℕ) (A : ℝ) : Prop where
  large : 1 ≤ A
  outer : ∀ i, (n i : ℝ)+1 ≤ A
  inner : ∀ i, (l i : ℝ) ≤ A

theorem bands [Fintype ι] [Fintype J] (n : ι → ℕ) (l : J → ℕ) : ∃ A, Bands n l A := by
  let N := ∑ i, (n i : ℝ)
  let L := ∑ i, (l i : ℝ)
  have hN : 0 ≤ N := by unfold N; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨N+1+L,⟨(le_add_of_nonneg_left hN).trans (le_add_of_nonneg_right hL),?_,?_⟩⟩
  · intro i
    exact (add_le_add_left
      (Finset.single_le_sum (fun j _ => Nat.cast_nonneg (n j)) (Finset.mem_univ i)) 1).trans
        (le_add_of_nonneg_right hL)
  · intro i
    exact (Finset.single_le_sum (fun j _ => Nat.cast_nonneg (l j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ N+1))

theorem Bands.thin {n : ι → ℕ} {l : J → ℕ} (h : Bands n l A)
    (hd : δ ∈ Ioc 0 1) (he : δ ≤ A⁻¹) (i : ι) : ((n i:ℝ)+1)*δ^6 ≤ 1 := by
  have hA := zero_lt_one.trans_le h.large
  exact (mul_le_mul (h.outer i)
    ((pow_le_of_le_one hd.1.le hd.2 (by decide : 6 ≠ (0:ℕ))).trans he)
    (pow_nonneg hd.1.le _) hA.le).trans_eq (mul_inv_cancel₀ hA.ne')

theorem Bands.derivatives {n : ι → ℕ} {l : J → ℕ} (h : Bands n l A)
    (hd : δ ∈ Ioc 0 1) (i : Index ι J) (k : ℕ) :
    Full k (factor (rate n l δ i) (offset i)).val ((A*δ⁻¹^8)^k) := by
  have hδ := hd.1
  have hh := (one_le_inv₀ hδ).mpr hd.2
  apply factor_full (one_le_mul_of_one_le_of_one_le h.large (one_le_pow₀ hh))
  rcases i with ⟨i,c⟩|i
  · rw [rate,abs_of_nonneg (by positivity),div_eq_mul_inv,← inv_pow]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (h.outer i))
      (pow_le_pow_right₀ hh (by decide)) (by positivity) (zero_le_one.trans h.large)
  · rw [rate,abs_of_nonneg (by positivity),div_eq_mul_inv,← pow_mul,← inv_pow]
    exact mul_le_mul_of_nonneg_right (h.inner i) (by positivity)

end NavierStokes.Three
