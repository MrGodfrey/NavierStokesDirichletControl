module

public import NavierStokes.BoundaryLocal.Jet
public import NavierStokes.BoundaryLocal.TimeStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform positive-time bounds through any prescribed order

At each step half the available time gap controls the differentiated
source and the other half controls the derivatives of the new state.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Linear

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {i : V →L[ℝ] H} {B : ℝ → V →L[ℝ] H} {f : ℝ → H}
  {a b s t M R δ : ℝ} {w : ℝ → V} {I : Set ℝ}

omit [CompleteSpace V] [CompleteSpace H] in
private theorem diff_source_bound {k : ℕ} (h : LocalForm i B I w f)
    (hB : ContDiff ℝ ∞ B) (ht : t ∈ I)
    (hb : JetBound (k+1) B t M) (hf : JetBound (k+1) f t R)
    {Y : ℝ} (hw : JetBound k w t Y) :
    JetBound k (fun z => deriv f z + deriv B z (w z)) t (R+2^k*M*Y) := by
  have hc : ContDiff ℝ ∞ (deriv B) := (hB.of_le (by simp : ∞+1 ≤ ∞)).deriv'
  have hd := hb.derivative.clm_apply hw hc.contDiffOn h.state h.openSet ht
  have hg := h.source.deriv_of_isOpen h.openSet (m := ∞) (by simp)
  exact hf.derivative.add hd (hg.contDiffAt (h.openSet.mem_nhds ht))
    ((hc.contDiffOn.clm_apply h.state).contDiffAt (h.openSet.mem_nhds ht))

private theorem shifted_deriv_bound {k : ℕ}
    (hc : IsCompactOperator i) (hi : Function.Injective i) (hB : ContDiff ℝ ∞ B)
    (h : LocalForm i B (Ioo a b) w f) (hδ : 0 < δ) (hl : δ ≤ 1)
    (ht : t ∈ Ioo (a+δ/2) b)
    (hb : ∀ z ∈ Ioo a b, JetBound (k+1) B z M)
    (hw : ∀ z ∈ Ioo a b, ‖w z‖ ≤ R ∧ JetBound (k+1) f z R) :
    ‖deriv w t‖ ≤ 2 * temporalConstant M * ((δ/2)⁻¹ * R) := by
  have hs : Icc (t-δ/4) t ⊆ Ioo a b := by
    intro z hz
    exact ⟨by linarith only [ht.1,hδ,hz.1],hz.2.trans_lt ht.2⟩
  have hst : t-δ/4 < t := by linarith only [hδ]
  have hm := hs (right_mem_Icc.mpr hst.le)
  have he := h.deriv_bound hc hi hB hst (by linarith only [hl]) hs
    (hb _ hm).nonneg (hw _ hm).2.nonneg
    (fun z hz => ⟨(hb z (hs hz)).base,(hb z (hs hz)).derivative.base⟩)
    (fun z hz => ⟨(hw z (hs hz)).1,(hw z (hs hz)).2.base,(hw z (hs hz)).2.derivative.base⟩)
  refine he.trans_eq ?_
  rw [sub_sub_cancel,div_eq_mul_inv,inv_div,inv_div]
  ring

/-- Powers of the reciprocal gap are uniform over subintervals and over
the states and sources. The exponent is independent of the drift bound. -/
theorem time_jet_bound (k : ℕ) :
    ∃ N : ℕ, ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {a b δ R : ℝ} {i : V →L[ℝ] H} {B : ℝ → V →L[ℝ] H}
        {w : ℝ → V} {f : ℝ → H}, IsCompactOperator i → Function.Injective i →
        ContDiff ℝ ∞ B → LocalForm i B (Ioo a b) w f →
        (∀ z ∈ Ioo a b, JetBound k B z M) →
        (∀ z ∈ Ioo a b, ‖w z‖ ≤ R ∧ JetBound k f z R) →
        0 < δ → δ ≤ 1 → ∀ t ∈ Ioo a b, a + δ ≤ t → JetBound k w t (C * δ⁻¹^N * R) := by
  induction k with
  | zero =>
    refine ⟨0,fun M _ => ⟨1,le_rfl,?_⟩⟩
    intro a b δ R i B w f _ _ _ _ _ hw _ _ t ht _
    simpa only [pow_zero,mul_one,one_mul] using JetBound.zero (hw t ht).1
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨N + (N+1),fun M hM => ?_⟩
    obtain ⟨C,hC,hstep⟩ := hN M hM
    have hc := zero_lt_one.trans_le hC
    have hp := temporalConstant_pos hM
    let L := 2 * temporalConstant M + (1 + 2^k * M * C)
    have hL : 0 ≤ L := by unfold L;positivity
    let A := C * L * 2^(N+(N+1))
    have hA : 0 ≤ A := by unfold A;positivity
    refine ⟨A+1,le_add_of_nonneg_left hA,?_⟩
    intro a b δ R i B w f hi hin hB h hb hw hδ hl t ht hat
    have hr := (hw t ht).2.nonneg
    let X := (δ/2)⁻¹
    have hx : 1 ≤ X := (one_le_inv₀ (half_pos hδ)).mpr ((half_lt_self hδ).le.trans hl)
    have hx0 := zero_le_one.trans hx
    have hx1 : X ≤ X^(N+1) := le_self_pow₀ hx (by omega)
    have hxN : X^N ≤ X^(N+1) := pow_le_pow_right₀ hx (Nat.le_succ _)
    let Y := X^(N+1) * R
    have hY : 0 ≤ Y := mul_nonneg (pow_nonneg hx0 _) hr
    have hry : R ≤ Y := le_mul_of_one_le_left hr (one_le_pow₀ hx)
    have hz : Ioo (a+δ/2) b ⊆ Ioo a b :=
      Ioo_subset_Ioo (le_add_of_nonneg_right (half_pos hδ).le) le_rfl
    have hv (z : ℝ) (hz' : z ∈ Ioo (a+δ/2) b) :
        ‖deriv w z‖ ≤ L * Y ∧ JetBound k (fun r => deriv f r + deriv B r (w r)) z
          (L * Y) := by
      have hm := hz hz'
      have hw' := hstep hi hin hB h (fun r hr => (hb r hr).lower (Nat.le_succ _))
        (fun r hr => ⟨(hw r hr).1,(hw r hr).2.lower (Nat.le_succ _)⟩)
        (half_pos hδ) ((half_lt_self hδ).le.trans hl) z hm hz'.1.le
      have hwy : JetBound k w z (C * Y) := hw'.mono (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxN hr) hc.le)
      constructor
      · refine (shifted_deriv_bound hi hin hB h hδ hl hz' hb hw).trans ?_
        unfold L
        rw [add_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx1 hr)
          (by positivity : 0 ≤ 2 * temporalConstant M)).trans
            (le_add_of_nonneg_right (by positivity))
      refine (diff_source_bound h hB hm (hb z hm) (hw z hm).2 hwy).mono ?_
      unfold L
      rw [add_mul,add_mul,one_mul,← mul_assoc (2^k * M)]
      exact (add_le_add hry le_rfl).trans (le_add_of_nonneg_left (by positivity))
    have he := hstep hi hin hB ((h.diff hB).mono isOpen_Ioo hz)
      (fun z hm => (hb z (hz hm)).lower (Nat.le_succ _)) hv
      (half_pos hδ) ((half_lt_self hδ).le.trans hl) t
      ⟨by linarith only [hat,hδ],ht.2⟩ (by linarith only [hat])
    have h1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hl
    refine JetBound.succ ((hw t ht).1.trans (le_mul_of_one_le_left hr
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hA) (one_le_pow₀ h1)))) (he.mono ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one : A ≤ A+1) (by positivity)) hr)
    unfold Y X A
    rw [inv_div,div_eq_mul_inv,mul_pow,mul_pow,pow_add 2 N (N+1),pow_add δ⁻¹ N (N+1)]
    exact le_of_eq (by ring)

end NavierStokes.Linear
