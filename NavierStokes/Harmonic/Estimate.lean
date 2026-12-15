module

public import NavierStokes.Harmonic.Primitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform smallness from a scaled primitive

The estimate holds on every prefix of length at most one, with constants
depending only on the bound for the drift. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Harmonic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {ω M : ℝ} {P : ℝ → H →L[ℝ] H}


open Remainder Linear

variable {K : ℝ} {p : ℝ → H}

theorem evolution (h : Linear.Solution i B a b x f w d)
    (hb : ContinuousOn B (Icc a b)) (hf : MemLp f 2 (timeMeasure a b)) :
    Evolution i 0 B a b x f w d (rhs B f w - d) := by
  refine ⟨h.strong.initial,h.strong.continuous,h.strong.rate,
    (rhs_mem hb hf h.strong.continuous).sub h.strong.rate,h.strong.primitive,h.strong.adjoint,?_⟩
  filter_upwards with t
  simp only [Pi.sub_apply,zero_apply,sub_zero,add_sub_cancel,rhs]

def total (i : V →L[ℝ] H) (δ K : ℝ) (w : ℝ → V) (p : ℝ → H) (t : ℝ) :=
  ‖i (w t)-p t‖^2 + δ^2*‖w t‖^2 + K^2

theorem integrated (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hM : 1 ≤ M) (hδ : 0 < δ) (hs : δ*M ≤ 1/4)
    (hab : a ≤ b) (hb : ∀ t ∈ Icc a b, ‖B t‖ ≤ M)
    (h : Evolution i 0 B a b x f w d g) (hp : ContDiff ℝ 1 p)
    (hK : ∀ t ∈ Icc a b, Budget i δ K (f t) (p t) (deriv p t)) :
    total i δ K w p b + (∫ t in a..b, ‖w t‖^2) ≤
      Real.exp ((4*M)^2*(b-a)) * total i δ K w p a := by
  have hy := (h.stokes.ac hab).sub hp.contDiffOn.absolutelyContinuousOnInterval
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hy
  have hm : AbsolutelyContinuousOnInterval (fun t => ‖i (w t)-p t‖^2) a b := by
    simpa only [sq,Function.comp_def,Pi.mul_def,Pi.sub_def] using hn.mul hn
  have hk : AbsolutelyContinuousOnInterval (fun _ => K^2) a b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  have ht : AbsolutelyContinuousOnInterval (total i δ K w p) a b :=
    (hm.add ((h.form_ac hc hi hab).const_mul (δ^2))).add hk
  apply energy_scalar hab ht (h.continuous.norm.pow 2) (fun _ _ => sq_nonneg _)
  filter_upwards [h.stokes.derivative hab,h.adjoint,h.equation,
    h.form_rate hc hi hab,ae_restrict_mem measurableSet_Ioo] with t hd ha he hr hy
  have hu : HasDerivAt (total i δ K w p)
      (2*⟪i (w t)-p t,d t-deriv p t⟫ + δ^2*(2*⟪d t,g t⟫)) t :=
    (((hd.sub (hp.differentiable (by norm_num) t).hasDerivAt).norm_sq).add
      (hr.const_mul (δ^2))).add_const (K^2)
  simp only [zero_apply,sub_zero] at he
  rw [hu.deriv]
  exact ⟨hu,rate hM hδ hs (hb t (Ioo_subset_Icc_self hy)) (hK t (Ioo_subset_Icc_self hy)) he ha⟩

def factor (M : ℝ) := 1 + Real.sqrt (6 * Real.exp ((4*M)^2))

theorem factor_pos (M : ℝ) : 0 < factor M := by unfold factor; positivity

theorem Primitive.estimate (h : Primitive i δ K a b f)
    (hc : IsCompactOperator i) (hi : Function.Injective i) (hm : ∀ v, ‖i v‖ ≤ ‖v‖)
    (hM : 1 ≤ M) (hδ : δ ∈ Ioc 0 1) (hs : δ*M ≤ 1/4) (hl : b-a ≤ 1)
    (hB : ContinuousOn B (Icc a b)) (hb : ∀ t ∈ Icc a b, ‖B t‖ ≤ M)
    (hw : Linear.Solution i B a b x f w d) (hx : ‖x‖ ≤ K) (ht : t ∈ Icc a b) :
    ‖i (w t)‖ ≤ factor M * K := by
  obtain ⟨p,hp,hK⟩ := h.exists_budget
  have he := evolution hw hB h.mem
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hu := integrated hc hi hM hδ.1 hs ht.1
    (fun r hr => hb r (Icc_subset_Icc_right ht.2 hr))
    (he.restrict le_rfl ht.1 ht.2) hp (fun r hr => hK r (Icc_subset_Icc_right ht.2 hr))
  have hkn := (norm_nonneg x).trans hx
  have h₁ (r) (hr : r ∈ Icc a b) : ‖p r‖ ≤ K :=
    (hK r hr).small.trans (mul_le_of_le_one_left hkn hδ.2)
  have h₂ : total i δ K w p a ≤ 6*K^2 := by
    unfold total
    rw [hw.strong.initial]
    have hj := (norm_sub_le _ _).trans (add_le_add ((hm _).trans hx) (h₁ a ha))
    have hj' := (mul_le_of_le_one_left (norm_nonneg x) hδ.2).trans hx
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hj 2,
      pow_le_pow_left₀ (mul_nonneg hδ.1.le (norm_nonneg x)) hj' 2]
  have h₃ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((sub_le_sub_right ht.2 a).trans hl) (sq_nonneg (4*M)))
  rw [mul_one] at h₃
  have h₄ : ‖i (w t)-p t‖ ≤ Real.sqrt (6 * Real.exp ((4*M)^2)) * K := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hn : 0 ≤ total i δ K w p a := by unfold total; positivity
    have hg := hu.trans (mul_le_mul h₃ h₂ hn (Real.exp_pos _).le)
    unfold total at hg
    linarith only [hg,sq_nonneg K,sq_nonneg (δ*‖w t‖),
      intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun r _ => sq_nonneg ‖w r‖)]
  unfold factor
  linarith only [norm_sub_norm_le (i (w t)) (p t),h₁ t ht,h₄]

end NavierStokes.Harmonic
