module

public import NavierStokes.Remainder.Absolute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two norms of the residual and the rapidly oscillating strain

The length scale is the smoothing scale. For the single direction control
it equals the square root of the layer width and the primitive P includes
the extra factor of the layer width. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {P : ℝ → H →L[ℝ] H}


structure Conservative (i : V →L[ℝ] H) (N : V →L[ℝ] H →L[ℝ] H) (C : ℝ) : Prop where
  skew : ∀ v q, ContinuousLinearMap.adjoint i q = v → ⟪N v q,i v⟫ = 0
  bound : ∀ v q, ContinuousLinearMap.adjoint i q = v →
    ∀ z, |⟪N v q,i z⟫| ≤ C * ‖v‖^2 * ‖z‖

structure FastBounds (i : V →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (f : ℝ → H)
    (P : ℝ → H →L[ℝ] H) (a b δ C : ℝ) : Prop where
  primitive : AbsolutelyContinuousOnInterval P a b
  size : ∀ t ∈ Icc a b, ‖P t‖ ≤ C
  strain : ∀ t ∈ Ioo a b, (P t).toLinearMap.IsSymmetric ∧
    ∃ R A : H →L[ℝ] H, ‖R‖ ≤ C ∧ ‖A‖ ≤ C ∧ HasDerivAt P (R + (δ^2)⁻¹ • A) t ∧
      ∀ v, ⟪B t v,i v⟫ + δ⁻¹ * ⟪A (i v),i v⟫ ≤ ‖v‖^2/8 + C * ‖i v‖^2
  drift : ∀ t ∈ Ioo a b, ∀ v, δ * ‖B t v‖ ≤ C * ‖v‖
  force : ∀ t ∈ Ioo a b, δ * ‖f t‖ ≤ C
  dual : ∀ t ∈ Ioo a b, ∀ z, |⟪f t,i z⟫| ≤ C * δ * ‖z‖

omit [CompleteSpace V] [CompleteSpace H] in
theorem FastBounds.restrict (h : FastBounds i B f P a b δ C)
    (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) : FastBounds i B f P s t δ C := by
  have hm := Ioo_subset_Ioo ha hb
  refine ⟨h.primitive.mono ?_,fun _ hu => h.size _ (Icc_subset_Icc ha hb hu),
    fun _ hu => h.strain _ (hm hu),fun _ hu => h.drift _ (hm hu),
    fun _ hu => h.force _ (hm hu),fun _ hu => h.dual _ (hm hu)⟩
  rw [uIcc_of_le hst,uIcc_of_le (ha.trans (hst.trans hb))]
  exact Icc_subset_Icc ha hb

theorem Conservative.bulk (hn : Conservative i N C) (h : FastBounds i B f P a b δ C)
    (ht : t ∈ Ioo a b) {v : V} {p q : H} (hq : ContinuousLinearMap.adjoint i q = v)
    (he : p + q = f t + B t v - N v q) {A : H →L[ℝ] H}
    (hs : ⟪B t v,i v⟫ + δ⁻¹ * ⟪A (i v),i v⟫ ≤ ‖v‖^2/8 + C * ‖i v‖^2) :
    ⟪p,i v⟫ + δ⁻¹ * ⟪A (i v),i v⟫ ≤
      C * δ * ‖v‖ + C * ‖i v‖^2 - 7*‖v‖^2/8 := by
  rw [eq_sub_iff_add_eq.mpr he,inner_sub_left,inner_sub_left,inner_add_left,
    hn.skew v q hq,← ContinuousLinearMap.adjoint_inner_left i v q,hq,real_inner_self_eq_norm_sq]
  linarith only [hs,(le_abs_self _).trans (h.dual t ht v)]

theorem Conservative.test (hn : Conservative i N C) (h : FastBounds i B f P a b δ C)
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (ht : t ∈ Ioo a b) {v z : V} {p q : H} (hq : ContinuousLinearMap.adjoint i q = v)
    (he : p + q = f t + B t v - N v q)
    (hi : ‖i z‖ ≤ 2 * δ * C * ‖i v‖) (hz : ‖z‖ ≤ 2 * C * ‖i v‖) :
    ⟪p,i z⟫ ≤ 2*C^2*δ*‖i v‖ + (2*C^2+2*C)*‖v‖*‖i v‖ + 2*C^2*‖i v‖*‖v‖^2 := by
  have hf := ((le_abs_self _).trans (h.dual t ht z)).trans
    (mul_le_mul_of_nonneg_left hz (mul_nonneg hC hδ.le))
  have hb : ⟪B t v,i z⟫ ≤ (C*‖v‖)*(2*C*‖i v‖) := by
    refine (real_inner_le_norm _ _).trans ?_
    calc
      _ ≤ ‖B t v‖ * (2*δ*C*‖i v‖) := by gcongr
      _ = (δ*‖B t v‖)*(2*C*‖i v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.drift t ht v) (by positivity)
  have hu := ((neg_le_abs _).trans (hn.bound v q hq z)).trans
    (mul_le_mul_of_nonneg_left hz (by positivity))
  have hg := ((neg_le_abs _).trans (abs_real_inner_le_norm v z)).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [eq_sub_iff_add_eq.mpr he,inner_sub_left,inner_sub_left,inner_add_left,
    ← ContinuousLinearMap.adjoint_inner_left i z q,hq]
  linarith only [hf,hb,hu,hg]

end NavierStokes.Remainder
