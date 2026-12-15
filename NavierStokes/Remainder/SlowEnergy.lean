module

public import NavierStokes.Remainder.Form
public import NavierStokes.Linear.Mass
public import NavierStokes.Energy.BootstrapBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-time estimate for the slow trajectory

Use a single weighted energy, form plus mass divided by the time scale,
so the stretching term can be absorbed without first estimating the mass.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {b t ε L K : ℝ} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}

/-- Mass and form bounds on the linear drift, allowing one term of
order `ε⁻¹ ‖i v‖ ‖q‖` in the form estimate. -/
structure SlowBounds (i : V →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (f : ℝ → H)
    (ε L : ℝ) : Prop where
  nonneg : 0 ≤ L
  force : ∀ t ∈ Icc 0 ε, ‖f t‖ ≤ L
  mass : ∀ t ∈ Icc 0 ε, ∀ v q, ContinuousLinearMap.adjoint i q = v →
    ⟪i v,B t v⟫ ≤ L * ε⁻¹ * ‖i v‖^2
  form : ∀ t ∈ Icc 0 ε, ∀ v q, ContinuousLinearMap.adjoint i q = v →
    ⟪B t v,q⟫ ≤ L * ε⁻¹ * ‖v‖^2 + L * ε⁻¹ * ‖i v‖ * ‖q‖

private def growth (L K : ℝ) : ℝ := 3*(L+K)^2 + 2*L^2 + 2*L + 2

private theorem scalar_bound {A M Q F G : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hF : F ≤ (Q/4 + (L+K))*Q + L*ε⁻¹*A^2 + L*ε⁻¹*M*Q - Q^2)
    (hG : G ≤ M*(Q/4 + (L+K)) + L*ε⁻¹*M^2) :
    2*F + ε⁻¹*(2*G) ≤ growth L K * ε⁻¹ * (A^2 + ε⁻¹*M^2 + ε) := by
  have ha : 2*L ≤ growth L K := by unfold growth; nlinarith [sq_nonneg (L+K)]
  have hm : 2*L^2 + 2*L + 2 ≤ growth L K := by unfold growth; nlinarith [sq_nonneg (L+K)]
  have hc : 3*(L+K)^2 ≤ growth L K := by unfold growth; nlinarith
  have ha' := mul_le_mul_of_nonneg_right ha (show 0 ≤ ε⁻¹*A^2 by positivity)
  have hm' := mul_le_mul_of_nonneg_right hm (show 0 ≤ ε⁻¹*(ε⁻¹*M^2) by positivity)
  rw [mul_add, mul_add (growth L K * ε⁻¹), mul_assoc _ _ ε,inv_mul_cancel₀ hε.ne',mul_one]
  linarith only [ha',hm',hc,hF,mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hε.le),
    sq_nonneg (Q - 2*(L+K)),sq_nonneg (Q - 2*L*ε⁻¹*M),sq_nonneg (Q - ε⁻¹*M),
    sq_nonneg (L+K - ε⁻¹*M),sq_nonneg Q,sq_nonneg (ε⁻¹*M)]

private theorem weighted_bound (h : SlowBounds i B f ε L) (hε : 0 < ε)
    (hK : 0 ≤ K) (hN : ∀ u q, ‖N u q‖ ≤ ‖u‖ *
      (1/4 * ‖q‖ + K * ‖ContinuousLinearMap.adjoint i q‖))
    (ht : t ∈ Icc 0 ε) {v : V} {p q : H}
    (hv : ‖v‖ ≤ 1) (hq : ContinuousLinearMap.adjoint i q = v)
    (he : p + q = f t + B t v - N v q) :
    2*⟪p,q⟫ + ε⁻¹*(2*⟪i v,p⟫) ≤ growth L K * ε⁻¹ * (‖v‖^2 + ε⁻¹*‖i v‖^2 + ε) := by
  have hn := hN v q
  rw [hq] at hn
  have hz : ‖f t - N v q‖ ≤ ‖q‖/4 + (L+K) := by
    have h' : ‖N v q‖ ≤ 1/4 * ‖q‖ + K * ‖v‖ :=
      hn.trans (mul_le_of_le_one_left (by positivity) hv)
    linarith only [norm_sub_le (f t) (N v q),h.force t ht,h',
      mul_le_of_le_one_right hK hv]
  have hp : p = f t - N v q + B t v - q := by
    rw [eq_sub_iff_add_eq,he]
    abel
  rw [hp,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq,inner_sub_right,
    inner_add_right,← ContinuousLinearMap.adjoint_inner_right i v q,hq,real_inner_self_eq_norm_sq]
  apply scalar_bound (Q := ‖q‖) h.nonneg hε
  · have h₁ := (real_inner_le_norm (f t - N v q) q).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
    linarith only [h₁,h.form t ht v q hq]
  · have h₂ := (real_inner_le_norm (i v) (f t - N v q)).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    linarith only [h₂,h.mass t ht v q hq,sq_nonneg ‖v‖]

private theorem estimate (hc : IsCompactOperator i) (hi : Function.Injective i)
    (h : SlowBounds i B f ε L) (hε : 0 < ε)
    (hK : 0 ≤ K) (hN : ∀ u q, ‖N u q‖ ≤ ‖u‖ *
      (1/4 * ‖q‖ + K * ‖ContinuousLinearMap.adjoint i q‖))
    (ht : t ∈ Icc 0 ε) (hw : Evolution i N B 0 t 0 f w d g)
    (hpre : ∀ s ∈ Ioo 0 t, ‖w s‖ < 1) :
    ‖w t‖^2 + ε⁻¹*‖i (w t)‖^2 ≤ Real.exp (growth L K) * ε := by
  have hL := h.nonneg
  have hC : 0 ≤ growth L K := by unfold growth; positivity
  have hM := Real.sq_sqrt (show 0 ≤ growth L K * ε⁻¹ by positivity)
  let E (s : ℝ) := ‖w s‖^2 + ε⁻¹*‖i (w s)‖^2 + ε
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (hw.stokes.ac ht.1)
  have hm : AbsolutelyContinuousOnInterval (fun s => ‖i (w s)‖ ^ 2) 0 t := by
    simpa only [sq,Function.comp_def,Pi.mul_def] using hn.mul hn
  have hk : AbsolutelyContinuousOnInterval (fun _ => ε) 0 t :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  have he : AbsolutelyContinuousOnInterval E 0 t :=
    ((hw.form_ac hc hi ht.1).add (hm.const_mul ε⁻¹)).add hk
  have hder : ∀ᵐ s ∂timeMeasure 0 t, HasDerivAt E (deriv E s) s ∧
      deriv E s ≤ (Real.sqrt (growth L K * ε⁻¹))^2 * E s - 0 := by
    filter_upwards [hw.stokes.derivative ht.1,hw.adjoint,hw.equation,
      hw.form_rate hc hi ht.1,ae_restrict_mem measurableSet_Ioo] with s hd ha heq hr hs
    have hy : HasDerivAt E (2*⟪d s,g s⟫ + ε⁻¹*(2*⟪i (w s),d s⟫)) s :=
      (hr.add (hd.norm_sq.const_mul ε⁻¹)).add_const ε
    rw [hy.deriv,hM,sub_zero]
    exact ⟨hy,weighted_bound h hε hK hN ⟨hs.1.le,hs.2.le.trans ht.2⟩ (hpre s hs).le ha heq⟩
  have hY := Linear.energy_scalar ht.1 he (G := fun _ => 0) continuousOn_const
    (fun _ _ => le_rfl) hder
  rw [intervalIntegral.integral_zero,add_zero,sub_zero,hM,
    show E 0 = ε by simp [E,hw.initial]] at hY
  have hex : growth L K * ε⁻¹ * t ≤ growth L K := by
    simpa only [mul_assoc,inv_mul_cancel₀ hε.ne',mul_one] using
      mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ growth L K * ε⁻¹ by positivity)
  exact (le_add_of_nonneg_right hε.le).trans (hY.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hex) hε.le))

/-- One constant works simultaneously for all short intervals, sources,
and drifts with these scaled bounds, and for every prefix. -/
theorem slow_estimate (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hn : Strong.Relative i N) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {B : ℝ → V →L[ℝ] H} {f : ℝ → H},
      0 < ε → C * ε < 1 → SlowBounds i B f ε L →
      ∀ {b : ℝ}, b ∈ Icc 0 ε → ∀ {w : ℝ → V} {d g : ℝ → H},
      Evolution i N B 0 b 0 f w d g →
      ‖w b‖ < 1 ∧ ‖w b‖^2 + ε⁻¹*‖i (w b)‖^2 ≤ C * ε := by
  obtain ⟨K,hK,hN⟩ := hn (1/4) (by norm_num)
  refine ⟨Real.exp (growth L K),Real.exp_pos _,?_⟩
  intro ε B f hε hs h b hb w d g hw
  have hstep : ∀ t ∈ Icc 0 b, (∀ s ∈ Ioo 0 t, ‖w s‖ < 1) →
      ‖w t‖^2 + ε⁻¹*‖i (w t)‖^2 ≤ Real.exp (growth L K) * ε := by
    intro t ht hp
    have hwt := hw.restrict le_rfl ht.1 ht.2
    rw [hw.initial] at hwt
    exact estimate hc hi h hε hK hN ⟨ht.1,ht.2.trans hb.2⟩ hwt hp
  have hbar : ∀ t ∈ Icc 0 b, ‖w t‖ < 1 := by
    refine Energy.below_barrier hw.continuous.norm (by simp [hw.initial]) ?_
    intro t ht hp
    have hsmall := (hstep t ht hp).trans_lt hs
    nlinarith only [hsmall,show 0 ≤ ε⁻¹*‖i (w t)‖^2 by positivity,sq_nonneg (‖w t‖-1)]
  exact ⟨hbar b (right_mem_Icc.mpr hb.1),hstep b (right_mem_Icc.mpr hb.1)
    (fun s hs => hbar s (Ioo_subset_Icc_self hs))⟩

end NavierStokes.Remainder
