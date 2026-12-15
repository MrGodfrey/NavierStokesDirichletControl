module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Positivity

/-! # Pointwise bounds through a fixed differential order -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Linear

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f g : E → F} {k n : ℕ} {x : E} {A B : ℝ} {s : Set E}

def JetBound (k : ℕ) (f : E → F) (x : E) (A : ℝ) : Prop :=
  ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ A

namespace JetBound

theorem base (h : JetBound k f x A) : ‖f x‖ ≤ A := by
  simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le _)

theorem nonneg (h : JetBound k f x A) : 0 ≤ A := (norm_nonneg _).trans h.base

theorem zero (h : ‖f x‖ ≤ A) : JetBound 0 f x A := by
  intro j hj
  obtain rfl := Nat.eq_zero_of_le_zero hj
  rwa [norm_iteratedFDeriv_zero]

theorem mono (h : JetBound k f x A) (hab : A ≤ B) : JetBound k f x B :=
  fun j hj => (h j hj).trans hab

theorem lower (h : JetBound k f x A) (hn : n ≤ k) : JetBound n f x A :=
  fun j hj => h j (hj.trans hn)

theorem congr (h : JetBound k f x A) (he : f =ᶠ[𝓝 x] g) : JetBound k g x A := by
  intro j hj
  rw [← iteratedFDerivWithin_univ,← (he.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq he.eq_of_nhds j,iteratedFDerivWithin_univ]
  exact h j hj

theorem derivative {v : ℝ → F} {t : ℝ} (h : JetBound (k+1) v t A) :
    JetBound k (deriv v) t A := by
  intro j hj
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,← iteratedDeriv_succ',
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact h _ (Nat.succ_le_succ hj)

theorem succ {v : ℝ → F} {t : ℝ} (h : ‖v t‖ ≤ A) (hv : JetBound k (deriv v) t A) :
    JetBound (k+1) v t A := by
  rintro (_|j) hj
  · rwa [norm_iteratedFDeriv_zero]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hv _ (Nat.le_of_succ_le_succ hj)

theorem add (h : JetBound k f x A) (h' : JetBound k g x B)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    JetBound k (f+g) x (A+B) := by
  intro j hj
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp : (j : ℕ∞ω) ≤ ∞)) (hg.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (h _ hj) (h' _ hj))

theorem sub (h : JetBound k f x A) (h' : JetBound k g x B)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    JetBound k (f-g) x (A+B) := by
  intro j hj
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp : (j : ℕ∞ω) ≤ ∞)) (hg.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (h _ hj) (h' _ hj))

theorem map (h : JetBound k f x A) (hf : ContDiffAt ℝ ∞ f x) (L : F →L[ℝ] G) :
    JetBound k (L ∘ f) x (‖L‖*A) := by
  intro j hj
  exact (L.norm_iteratedFDeriv_comp_left hf (by simp : (j : ℕ∞ω) ≤ ∞)).trans
    (mul_le_mul_of_nonneg_left (h _ hj) (norm_nonneg _))

private theorem product_sum {v : E → G} (h : JetBound k f x A) (hv : JetBound k v x B)
    (ho : IsOpen s) (hx : x ∈ s) (hn : n ≤ k) :
    (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f s x‖ *
      ‖iteratedFDerivWithin ℝ (n-i) v s x‖) ≤ 2^k * A * B := by
  refine (Finset.sum_le_sum (g := fun i => (n.choose i : ℝ) * A * B) ?_).trans ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ ho hx,iteratedFDerivWithin_of_isOpen _ ho hx]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h i
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi) |>.trans hn)) (by positivity))
      (hv _ ((Nat.sub_le _ _).trans hn)) (norm_nonneg _)
      (mul_nonneg (by positivity) h.nonneg)
  rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,
    Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) h.nonneg) hv.nonneg

theorem clm_apply {L : E → F →L[ℝ] G} (hL : JetBound k L x A) (h : JetBound k f x B)
    (hs : ContDiffOn ℝ ∞ L s) (hf : ContDiffOn ℝ ∞ f s) (ho : IsOpen s) (hx : x ∈ s) :
    JetBound k (fun t => L t (f t)) x (2^k * A * B) := by
  intro j hj
  rw [← iteratedFDerivWithin_of_isOpen _ ho hx]
  exact (norm_iteratedFDerivWithin_clm_apply hs hf ho.uniqueDiffOn hx
    (by simp : (j : ℕ∞ω) ≤ ∞)).trans (product_sum hL h ho hx hj)

theorem bilinear {v : E → G} (h : JetBound k f x A) (hv : JetBound k v x B)
    (hf : ContDiffOn ℝ ∞ f s) (hs : ContDiffOn ℝ ∞ v s) (ho : IsOpen s) (hx : x ∈ s)
    (L : F →L[ℝ] G →L[ℝ] H) :
    JetBound k (fun t => L (f t) (v t)) x (‖L‖ * (2^k * A * B)) := by
  intro j hj
  rw [← iteratedFDerivWithin_of_isOpen _ ho hx]
  exact (L.norm_iteratedFDerivWithin_le_of_bilinear hf hs ho.uniqueDiffOn hx
    (by simp : (j : ℕ∞ω) ≤ ∞)).trans
      (mul_le_mul_of_nonneg_left (product_sum h hv ho hx hj) (norm_nonneg L))

end JetBound

end NavierStokes.Linear
