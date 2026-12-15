module

public import NavierStokes.Spaces.ZeroExtend
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A one-variable second derivative test and the strict maximum principle

Only the second derivatives on coordinate lines are needed.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Potential

/-- Derivatives of orders one and two at the origin of a line. -/
def TwiceAtZero (f : ℝ → ℝ) (p q : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) ∧ g 0 = p ∧ HasDerivAt g q 0

namespace TwiceAtZero

variable {f g : ℝ → ℝ} {p q r s : ℝ}

theorem first (h : TwiceAtZero f p q) : HasDerivAt f p 0 := by
  obtain ⟨_,h, rfl, _⟩ := h
  exact h.self_of_nhds

theorem sub (h : TwiceAtZero f p q) (h' : TwiceAtZero g r s) :
    TwiceAtZero (fun t => f t - g t) (p - r) (q - s) := by
  obtain ⟨u,hu,rfl,hu'⟩ := h
  obtain ⟨v,hv,rfl,hv'⟩ := h'
  refine ⟨fun t => u t - v t, ?_, rfl, hu'.sub hv'⟩
  filter_upwards [hu,hv] with t ht ht' using ht.sub ht'

theorem mul (h : TwiceAtZero f p q) (c : ℝ) :
    TwiceAtZero (fun t => c * f t) (c * p) (c * q) := by
  obtain ⟨u, hu, rfl, hu'⟩ := h
  refine ⟨fun t => c * u t, ?_, rfl, hu'.const_mul c⟩
  filter_upwards [hu] with t ht using ht.const_mul c

theorem scale (h : TwiceAtZero f p q) (c : ℝ) :
    TwiceAtZero (fun t => f (c * t)) (p * c) (q * c ^ 2) := by
  obtain ⟨u,hu,rfl,hu'⟩ := h
  have hc (t : ℝ) : HasDerivAt (fun s => c * s) c t := by
    simpa using (hasDerivAt_id' t).const_mul c
  have h₀ : Tendsto (fun t => c * t) (𝓝 0) (𝓝 0) := by simpa using (hc 0).continuousAt.tendsto
  refine ⟨fun t => u (c * t) * c, ?_, by simp, ?_⟩
  · filter_upwards [h₀.eventually hu] with t ht using ht.comp t (hc t)
  · rw [sq, ← mul_assoc]
    have h' : HasDerivAt u q (c * 0) := by rwa [mul_zero]
    exact (h'.comp 0 (hc 0)).mul_const c

theorem quadratic (a b c : ℝ) :
    TwiceAtZero (fun t => a + b * t + c * t ^ 2) b (2 * c) := by
  refine ⟨fun t => b + 2 * c * t, Eventually.of_forall fun t => ?_, by simp, ?_⟩
  · simp only [sq]
    convert ((((hasDerivAt_id' t).const_mul b).const_add a).add
      (((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).const_mul c)) using 1
    ring
  · simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * c)).const_add b

theorem nonpos (h : TwiceAtZero f p q) (hm : IsLocalMax f 0) : q ≤ 0 := by
  obtain ⟨u, hu, rfl, hu'⟩ := h
  have hz := hm.hasDerivAt_eq_zero hu.self_of_nhds
  by_contra! hq
  have hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u t := by
    filter_upwards [hu'.tendsto_slope_zero_right.eventually (lt_mem_nhds hq),
      self_mem_nhdsWithin] with t ht hp
    simp only [zero_add, hz, sub_zero, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_pos.mpr (show 0 < t from hp)).le
  obtain ⟨b, hb, h⟩ := (nhdsGT_basis_of_exists_gt (exists_gt (0 : ℝ))).eventually_iff.mp
    (hg.and ((hu.and hm).filter_mono nhdsWithin_le_nhds))
  obtain ⟨x,hx,hb'⟩ := exists_between hb
  have hd (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt f (u t) t := by
    rcases ht.1.eq_or_lt with rfl | ht'
    · exact hu.self_of_nhds
    exact (h ⟨ht',ht.2.trans_lt hb'⟩).2.1
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f u hx
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hpos := (h (show c ∈ Ioo 0 b from ⟨hc.1,hc.2.trans hb'⟩)).1
  have hle : f x ≤ f 0 := (h (show x ∈ Ioo 0 b from ⟨hx,hb'⟩)).2.2
  rw [he] at hpos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
    (sub_nonneg.mpr hx.le))) hpos

end TwiceAtZero

variable {d : ℕ}

theorem strict_maximum {K : Set (Point d)} (hc : IsCompact K) (f : Point d → ℝ)
    (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, 0 < f x → K ∈ 𝓝 x ∧ ∃ p q : Fin d → ℝ,
      (∀ i, TwiceAtZero (fun t => f (x + t • axis i)) (p i) (q i)) ∧ 0 < ∑ i, q i) :
    ∀ x ∈ K, f x ≤ 0 := by
  intro y hy
  by_contra! hpos
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨y,hy⟩ hf
  obtain ⟨hk,p,q,hd,hq⟩ := h x hx (hpos.trans_le (hm hy))
  refine (not_le_of_gt hq) (Finset.sum_nonpos fun i _ => (hd i).nonpos ?_)
  have ht : Tendsto (fun t : ℝ => x + t • axis i) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul (tendsto_const_nhds (x := axis i)))
  filter_upwards [ht hk] with t ht'
  simp only [zero_smul, add_zero]
  exact hm ht'

end NavierStokes.Potential
