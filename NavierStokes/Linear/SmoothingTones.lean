module

public import NavierStokes.Linear.SmoothingJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite derivative bounds on the actual scalar control -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Smooth
variable {n : ℕ} {D : Domain n} {Q : Set (Point n)} {j : Fin n}
    {I J : Set ℝ} {a h : ℝ} {χ : Smooth ℝ}

open Stress.Osc Real

def tones (i : Fin 4) := i.val + 1

theorem tones_pos (i : Fin 4) : 0 < tones i := Nat.succ_pos _

theorem tones_injective : Function.Injective tones :=
  fun _ _ h => Fin.ext (Nat.succ.inj h)

variable {δ A B : ℝ} {k d : ℕ} {f g : Smooth (SpaceTime n)}

theorem Full.mul (hf : Full k f.val A) (hg : Full k g.val B) :
    Full k (f*g).val (2^k*A*B) := by
  intro z
  have ht := (hf z).bilinear (hg z) (regular f).contDiffOn (regular g).contDiffOn
    isOpen_univ (mem_univ _) (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
  exact ht.mono (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (by positivity) (hf z).nonneg) (hg z).nonneg)
    ContinuousLinearMap.opNorm_lsmul_le)

theorem Full.plus (hf : Full k f.val A) (hg : Full k g.val B) :
    Full k (f+g).val (A+B) :=
  fun z => (hf z).add (hg z) (regular _).contDiffAt (regular _).contDiffAt

theorem cos_le (l : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ l Real.cos t‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  suffices ‖iteratedDeriv l Real.cos t‖ ≤ 1 ∧ ‖iteratedDeriv l Real.sin t‖ ≤ 1 from this.1
  induction l with
  | zero => simpa [Real.norm_eq_abs] using And.intro (Real.abs_cos_le_one t) (Real.abs_sin_le_one t)
  | succ l ih =>
    rw [Real.iteratedDeriv_add_one_cos,Real.iteratedDeriv_add_one_sin,Pi.neg_apply,norm_neg]
    exact ih.symm

theorem oscillator_bound (n k : ℕ) (hd : δ ∈ Ioc 0 1) (i : Fin 4) :
    Full (n := n) k (pulseFactor tones δ i).val ((4*δ⁻¹^2)^k) := by
  let L := freq tones δ i • ContinuousLinearMap.fst ℝ ℝ (Point n)
  have he : (pulseFactor tones δ i : Smooth (SpaceTime n)).val = Real.cos ∘ L := by
    funext z
    exact pulse_eval tones δ i z.1 z.2
  have hp := hd.1
  have ht : (tones i:ℝ) ≤ 4 := by exact_mod_cast (show tones i ≤ 4 by unfold tones; omega)
  have hL : ‖L‖ ≤ 4*δ⁻¹^2 := by
    refine L.opNorm_le_bound (by positivity) fun z => ?_
    change ‖freq tones δ i * z.1‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by unfold freq; positivity : 0 ≤ freq tones δ i)]
    exact mul_le_mul (by rw [freq,div_eq_mul_inv,inv_pow];gcongr)
      (norm_fst_le _) (norm_nonneg _) (by positivity)
  have hu : 1 ≤ 4*δ⁻¹^2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ((one_le_inv₀ hp).mpr hd.2))
  rw [he]
  intro z l hl
  rw [L.iteratedFDeriv_comp_right Real.contDiff_cos z (by simp : (l : ℕ∞ω) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (cos_le _ _)).trans ?_
  simpa using (pow_le_pow_left₀ (norm_nonneg L) hL l).trans (pow_le_pow_right₀ hu hl)

def controlCoeff (m : ℕ) : ℝ := 6 + 3*4*2^(m+2)*4^(m+2)

theorem control_bound {P : Domain 2} {S : Set (Point 2)} {j : Fin 2}
    {W : Fin 4 → Wave P I S j} {p : Smooth (SpaceTime 2)} {G : Fin 2 → Smooth (SpaceTime 2)}
    (hW : ∀ i, WaveBounds d (W i) B (B^2)) (hp : Full d p.val (B^2))
    (hf : ∀ i, Full d (G i).val (B^2)) (hk : k+2 ≤ d)
    (hd : δ ∈ Ioc 0 1) (hb : B ∈ Icc 0 1) :
    Full k (scalarBody tones W δ G p).val (controlCoeff k * B * δ⁻¹^(2*(k+2))) := by
  have hc := Full.total fun i => ((hW i).force j).lower (show k ≤ d by omega)
  have h₁ := (((hf j).lower (show k ≤ d by omega)).plus hc).plus
    ((hp.lower (show k+1 ≤ d by omega)).spatial j)
  have h₂ := (Full.total fun i =>
    (oscillator_bound 2 (k+2) hd i).mul ((hW i).input.lower hk)).heat
  refine (h₁.plus h₂).mono ?_
  rw [Fintype.card_fin]
  have ht : 1 ≤ δ⁻¹^(2*(k+2)) := one_le_pow₀ ((one_le_inv₀ hd.1).mpr hd.2)
  have hm := (pow_le_of_le_one hb.1 hb.2 (by decide : 2 ≠ (0:ℕ))).trans
    (le_mul_of_one_le_right hb.1 ht)
  unfold controlCoeff
  simp only [Nat.cast_ofNat,mul_pow,← pow_mul]
  linarith only [hm]

end Smoothing
end NavierStokes.Linear
