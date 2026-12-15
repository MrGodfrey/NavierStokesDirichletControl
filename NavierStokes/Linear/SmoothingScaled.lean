module

public import NavierStokes.Linear.SmoothingNormalized
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Scaling a normalized wave family to a physical interval -/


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

open Stress.BoxVolume

variable {k : ℕ} {τ M B ε : ℝ} {K : Set (Point n)}

theorem const_full (n k : ℕ) (hτ : 0 ≤ τ) :
    Full (n := n) k (fun z => (Smooth.const τ).val z.1) τ := by
  rintro z (_|l) _
  · rw [norm_iteratedFDeriv_zero]
    exact le_of_eq (Real.norm_of_nonneg hτ)
  change ‖iteratedFDeriv ℝ (l+1) (fun _ : SpaceTime n => τ) z‖ ≤ τ
  rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
  exact hτ

theorem reduce_support (hh : 0 < h) (τ : ℝ) {f : Smooth (SpaceTime n)}
    (hf : tsupport f.val ⊆ Icc (a+h/4) (a+3*h/5) ×ˢ K) (hk : IsCompact K) :
    tsupport (pull a h (Smooth.const τ) f).val ⊆ unitCore ×ˢ K := by
  apply closure_minimal _ (isClosed_Icc.prod hk.isClosed)
  rintro ⟨t,x⟩ hz
  change τ * f.val (a+h*t,x) ≠ 0 at hz
  obtain ⟨⟨h₁,h₂⟩,hx⟩ := hf (subset_tsupport f.val (right_ne_zero_of_mul hz))
  change a+h/4 ≤ a+h*t at h₁
  change a+h*t ≤ a+3*h/5 at h₂
  exact ⟨⟨le_of_mul_le_mul_left (by linarith) hh,le_of_mul_le_mul_left (by linarith) hh⟩,hx⟩

theorem reduce_full (hh : h ∈ Ioc 0 1) (hτ : 0 < τ)
    {f : Smooth (SpaceTime n)} (hf : Full k f.val (τ^2 * ε)) (a : ℝ) :
    Full k (pull a h (Smooth.const (τ^2)⁻¹) f).val ε := by
  have H (z : SpaceTime n) := slot_jet (regular f) (le_refl 1)
    (show |h| ≤ 1 by rw [abs_of_pos hh.1]; exact hh.2) z (hf (slot a h z))
  intro z l hl
  change ‖iteratedFDeriv ℝ l ((τ^2)⁻¹ • (f.val ∘ slot a h)) z‖ ≤ ε
  rw [iteratedFDeriv_const_smul_apply (((regular f).comp (slot_smooth a h)).contDiffAt.of_le
    (by simp)),norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (τ^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (H z l hl) (by positivity)).trans ?_
  rw [one_pow,mul_one,inv_mul_cancel_left₀ (by positivity)]

theorem restore_time (a : ℝ) (hh : 0 < h) (τ : ℝ) :
    Retimes (Ioo 0 (2/3)) (Ioo a (a+2*h/3)) (-a/h) h⁻¹ (Smooth.const τ) := by
  refine ⟨(inv_pos.mpr hh).ne',fun t _ ht => ?_⟩
  rw [show -a/h+h⁻¹*t = (t-a)/h by ring] at ht
  constructor
  · linarith [(lt_div_iff₀ hh).mp ht.1]
  · linarith [(div_lt_iff₀ hh).mp ht.2]

theorem restore_pull (a : ℝ) (hh : 0 < h) (hτ : 0 < τ) (f : Smooth (SpaceTime n)) :
    f = pull (-a/h) h⁻¹ (Smooth.const τ ^ 2) (pull a h (Smooth.const (τ^2)⁻¹) f) := by
  apply Smooth.ext
  rintro ⟨t,x⟩
  change f.val (t,x) = τ^2 * ((τ^2)⁻¹ * f.val (a+h*(-a/h+h⁻¹*t),x))
  rw [show a+h*(-a/h+h⁻¹*t) = t by field_simp; ring,mul_inv_cancel_left₀ (by positivity)]

theorem restore_box {P : Domain 2} {S : Set (Point 2)} {f : Fin 2 → Smooth (SpaceTime 2)}
    (hh : h ∈ Ioc 0 1) (hτ : 0 < τ) (hm : 1 ≤ M) (hb : 2^k*τ*(M*h⁻¹^k) ≤ B)
    (ans : BoxAnswer P (Ioo 0 (2/3)) S k
      (fun i => pull a h (Smooth.const (τ^2)⁻¹) (f i)) M M) :
    BoxAnswer P (Ioo a (a+2*h/3)) S k f B (B^2) := by
  have ht := hh.1
  have hi := (one_le_inv₀ ht).mpr hh.2
  refine (ans.pull (restore_time a ht τ) (restore_pull a ht hτ _)
    (const_full 2 k hτ.le) (M' := τ^2) ?_ hi (le_of_eq (abs_of_pos (inv_pos.mpr ht)))).mono
      hb ?_
  · have he : (Smooth.const τ : Smooth ℝ)^2 = Smooth.const (τ^2) := by
      apply Smooth.ext
      intro x
      rw [map_pow,ev_const,ev_const]
    rw [he]
    exact const_full 2 k (sq_nonneg τ)
  have hp : 1 ≤ 2^k*(M*h⁻¹^k) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hi))
  have hmp := zero_lt_one.trans_le hm
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb 2)
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ 2^k*τ^2*(M*h⁻¹^k)) hp).trans_eq (by ring)

theorem scaled_moments {P : Domain 2} {l r : Fin 2 → ℝ} {S : Set (Point 2)}
    (hlr : ∀ i, l i < r i) (hQ : P.IsInteriorControl (region l r))
    (hk : IsCompact S) (hi : S ⊆ region l r) (k : ℕ) :
    ∃ d : ℕ, k ≤ d ∧ ∃ ε M : ℝ, ε ∈ Ioc (0:ℝ) 1 ∧ 1 ≤ M ∧
      ∀ {a h τ B : ℝ}, h ∈ Ioc (0:ℝ) 1 → 0 < τ → M*τ*h⁻¹^k ≤ B →
      ∀ f : Fin 2 → Smooth (SpaceTime 2),
      (∀ i, tsupport (f i).val ⊆ Icc (a+h/4) (a+3*h/5) ×ˢ S) →
      (∀ i, Full d (f i).val (τ^2 * ε)) →
      BoxAnswer P (Ioo a (a+2*h/3)) (region l r) k f B (B^2) ∧
      (∀ i, Full k (f i).val (B^2)) := by
  obtain ⟨d,ε,M,hε,hM,h⟩ := normalized_moments hlr hQ hk hi k
  have hm : 1 ≤ 2^k*M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM
  refine ⟨d+k,Nat.le_add_left _ _,min ε 1,2^k*M,
    ⟨lt_min hε zero_lt_one,min_le_right _ _⟩,hm,?_⟩
  intro a u τ B hu ht hb f hs hf
  constructor
  · refine restore_box hu ht hM ((le_of_eq (by ring)).trans hb) ?_
    refine h _ (fun i => reduce_support hu.1 _ (hs i) hk) (fun i => reduce_full hu ht ?_ a)
    intro z
    exact ((hf i z).lower (Nat.le_add_right _ _)).mono
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
  have htB : τ ≤ B := (le_mul_of_one_le_left ht.le hm).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ ((one_le_inv₀ hu.1).mpr hu.2))).trans hb)
  intro i z
  exact ((hf i z).lower (Nat.le_add_left _ _)).mono
    ((mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _)).trans
      (pow_le_pow_left₀ ht.le htB 2))

end Smoothing
end NavierStokes.Linear
