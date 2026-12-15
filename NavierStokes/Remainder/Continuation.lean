module

public import NavierStokes.Remainder.Local
public import NavierStokes.Remainder.Form
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuation on the basis of a form-norm estimate

A single local time works for all initial values in a fixed ball and
all restrictions of the data. The bound is needed only at the right
endpoint of each solution issued from the original initial state.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

open Stokes Strong

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b r : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {f : ℝ → H}

theorem continue_of_bound (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hn : Relative i N) (hab : a ≤ b) (hB : ContinuousOn B (Icc a b))
    (hf : MemLp f 2 (timeMeasure a b)) (hx : ‖x‖ ≤ r)
    (he : ∀ t ∈ Icc a b, ∀ w d g, Evolution i N B a t x f w d g → ‖w t‖ ≤ r) :
    ∃ w d g, Evolution i N B a b x f w d g := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have hM' := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab))
  let R := max r ‖hf.toLp _‖
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_right ..)
  obtain ⟨T,hT,ht⟩ := local_exists hc hi hn hR hM'
  have hstep (s t) (hs : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
      (hlen : t-s < T) (y : V) (hy : ‖y‖ ≤ r) :
      ∃ w d g, Evolution i N B s t y f w d g := by
    have hm := timeMeasure_mono hs htb
    have hj := hf.mono_measure hm
    have hnorm : ‖hj.toLp _‖ ≤ ‖hf.toLp _‖ := by
      rw [Lp.norm_toLp,Lp.norm_toLp]
      exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ hm)
    have hsub := Icc_subset_Icc hs htb
    exact ht hst hlen (hB.mono hsub) (fun t h => hM t (hsub h)) y hj
      (hy.trans (le_max_left ..)) (hnorm.trans (le_max_right ..))
  have H (n : ℕ) (t : ℝ) (h : t ∈ Icc a b) (hs : t-a ≤ n*(T/2)) :
      ∃ w d g, Evolution i N B a t x f w d g := by
    induction n generalizing t with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hs
      exact hstep a t le_rfl h.1 h.2 (hs.trans_lt hT) x hx
    | succ n ih =>
      let s := max a (t-T/2)
      have h₁ : a ≤ s := le_max_left ..
      have h₂ : s ≤ t := max_le h.1 (sub_le_self _ (by positivity))
      have h₃ : s ∈ Icc a b := ⟨h₁,h₂.trans h.2⟩
      have h₄ : s-a ≤ n*(T/2) := by
        rw [sub_le_iff_le_add]
        apply max_le
        · exact le_add_of_nonneg_left (by positivity)
        · rw [Nat.cast_succ,add_mul] at hs
          linarith only [hs]
      obtain ⟨w,d,g,hw⟩ := ih s h₃ h₄
      have hlen : t-s < T := by linarith only [hT,show t-T/2 ≤ s from le_max_right ..]
      obtain ⟨u,p,q,hu⟩ := hstep s t h₁ h₂ h.2 hlen (w s) (he s h₃ w d g hw)
      exact ⟨_,_,_,hw.join hu h₁ h₂⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(T/2))
  exact H n b (right_mem_Icc.mpr hab) ((div_lt_iff₀ (by positivity)).mp hn).le

end NavierStokes.Remainder
