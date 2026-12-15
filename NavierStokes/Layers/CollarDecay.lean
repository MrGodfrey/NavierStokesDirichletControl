module

public import NavierStokes.Layers.CollarTruncate
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Exponential tails beyond a receding cutoff -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace NavierStokes.Layers

variable {R c δ z : ℝ}

theorem tail_gain (hR : 0 < R) (hc : 0 < c) (N : ℕ) (hδ : 0 < δ) (hz : 0 ≤ z)
    (h : R ≤ δ*z) :
    Real.exp (-c*z) ≤ ((N.factorial : ℝ)/(c/2*R)^N) * δ^N * Real.exp (-(c/2)*z) := by
  have h₀ : 0 < (N.factorial : ℝ) := by positivity
  have hp := (div_le_iff₀ h₀).mp (Real.pow_div_factorial_le_exp (c/2*z) (by positivity) N)
  have hh : (c/2*R)^N ≤ δ^N * (Real.exp (c/2*z) * N.factorial) := by
    calc
      _ ≤ (c/2*(δ*z))^N := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h (by positivity)) _
      _ = δ^N * (c/2*z)^N := by rw [show c/2*(δ*z) = δ*(c/2*z) by ring,mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-c*z)).le
  rw [mul_assoc,show Real.exp (c/2*z) * N.factorial * Real.exp (-c*z) =
    (N.factorial : ℝ) * Real.exp (-(c/2)*z) by
      rw [mul_comm _ (N.factorial : ℝ),mul_assoc,← Real.exp_add]; congr 2; ring] at hh'
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hh'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def DecayAt (k : ℕ) (f : ℝ → E) (c M z : ℝ) : Prop :=
  ∀ j ≤ k, ‖iteratedDeriv j f z‖ ≤ M * Real.exp (-c*z)

theorem cutoff_error {a : ℝ → ℝ} {A L : ℝ} (ha : ContDiff ℝ ∞ a)
    (hR : 0 < R) (hnear : ∀ t, |t| < R → a t = 0)
    (hfar : ∀ t, A < |t| → a t = L) (hc : 0 < c) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ z M : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ z → 0 ≤ M →
      ∀ f : ℝ → E, ContDiff ℝ ∞ f → DecayAt k f c M z →
        ‖iteratedDeriv k (fun t => a (δ*t) • f t) z‖ ≤ C * M * δ^N * Real.exp (-(c/2)*z) := by
  choose b hb using fun j : ℕ => (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    (ha.continuous_iteratedDeriv j (by simp)).continuousOn
  let B := fun j => |b j| + |L|
  have hB (j : ℕ) (t : ℝ) : ‖iteratedDeriv j a t‖ ≤ B j := by
    by_cases ht : |t| ≤ A
    · exact (hb j _ (abs_le.mp ht)).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    have he : a =ᶠ[𝓝 t] fun _ => L :=
      (continuousAt_id.abs.eventually (lt_mem_nhds (lt_of_not_ge ht))).mono fun _ h => hfar _ h
    rw [he.iteratedDeriv_eq j,iteratedDeriv_const]
    split <;> simp only [B,norm_zero,Real.norm_eq_abs] <;> linarith [abs_nonneg (b j),abs_nonneg L]
  let K := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * B j
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => by unfold B; positivity
  let G := (N.factorial : ℝ)/(c/2*R)^N
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨K * G,mul_nonneg hK hG,?_⟩
  intro δ z M hδ hd hz hm f hf he
  by_cases hn : |δ*z| < R
  · have hh : (fun t => a (δ*t) • f t) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(continuousAt_id.const_mul δ).abs.eventually (gt_mem_nhds hn)] with t ht
      rw [hnear (δ*t) ht,zero_smul]
    rw [hh.iteratedDeriv_eq k,iteratedDeriv_const,ite_self,norm_zero]
    positivity
  have ht := tail_gain hR hc N hδ hz
    (by rwa [abs_of_nonneg (mul_nonneg hδ.le hz),not_lt] at hn)
  have hs : ContDiff ℝ ∞ (fun t => a (δ*t)) := ha.comp (contDiff_const.mul contDiff_id)
  have h := norm_iteratedFDeriv_smul_le hs hf z (n := k) (by simp)
  simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  apply h.trans
  calc
    _ ≤ K * (M * Real.exp (-c*z)) := by
      unfold K
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      have hj : ‖iteratedDeriv j (fun t => a (δ*t)) z‖ ≤ B j := by
        rw [iteratedDeriv_comp_const_mul (ha.of_le (by simp : (j : ℕ∞ω) ≤ ∞)) δ,norm_mul,
          Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hδ.le _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hδ.le hd)).trans (hB _ _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hj (by positivity)) (he _ (Nat.sub_le _ _))
        (norm_nonneg _) (by unfold B; positivity)
    _ ≤ K * (M * (G * δ^N * Real.exp (-(c/2)*z))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hm) hK
    _ = _ := by ring

end NavierStokes.Layers
