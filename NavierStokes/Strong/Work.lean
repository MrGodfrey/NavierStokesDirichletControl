module

public import NavierStokes.Strong.Reference
public import NavierStokes.Pressure.TestPathLeray
import Mathlib.Tactic.Linarith

/-! # The work identity and graph tests for a strong trajectory -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}
    {F : NavierStokes.Force n}

set_option maxHeartbeats 500000

theorem Solution.ac (h : Solution D.VEmbed N a b x f w d g) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (D.VEmbed ∘ w) a b ∧
      ∀ᵐ t ∂timeMeasure a b, HasDerivAt (D.VEmbed ∘ w) (d t) t := by
  let P := fun t => D.VEmbed x + ∫ s in a..t, d s
  have heq : EqOn P (D.VEmbed ∘ w) (Icc a b) := fun t ht => by
    dsimp only [P,Function.comp_apply]
    rw [intervalIntegral.integral_of_le ht.1,← h.primitive t ht]
  have hi : IntervalIntegrable d volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (h.rate.integrable (by norm_num))
  have h0 : AbsolutelyContinuousOnInterval (fun _ => D.VEmbed x) a b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  refine ⟨(h0.add (Energy.Galerkin.primitive_ac hi)).congr
    (by rw [uIcc_of_le hab]; exact heq), ?_⟩
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hi.ae_hasDerivAt_integral] with t hd ht
  have hp : HasDerivAt P (d t) t :=
    (hd (Icc_subset_uIcc (Ioo_subset_Icc_self ht)) a left_mem_uIcc).const_add _
  exact hp.congr_of_eventuallyEq (heq.symm.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))

theorem work_test {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v u' v' : ℝ → H} (hab : a ≤ b)
    (hu : AbsolutelyContinuousOnInterval u a b) (hv : ContDiff ℝ 1 v)
    (ha : v a = 0) (hb : v b = 0)
    (hdu : ∀ᵐ t ∂timeMeasure a b, HasDerivAt u (u' t) t)
    (hdv : ∀ t, HasDerivAt v (v' t) t) :
    (∫ t, -(⟪v' t,u t⟫ + ⟪v t,u' t⟫) ∂timeMeasure a b) = 0 := by
  have hi := (Energy.ac_inner_paths hv.contDiffOn.absolutelyContinuousOnInterval hu).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo,ha,hb,inner_zero_left,
    inner_zero_left,sub_zero] at hi
  rw [integral_neg,neg_eq_zero,← hi]
  apply integral_congr_ae
  filter_upwards [hdu] with t ht
  rw [add_comm]
  exact ((hdv t).inner ℝ ht).deriv.symm

theorem Solution.graphWeak (h : Solution D.VEmbed N a b x f w d g)
    (hn : Realizes D hd N) (hab : a ≤ b) :
    Pressure.GraphWeak hd w (fun t => D.load (f t)) a b := by
  intro φ hφ _ hs
  let v := D.VEmbed ∘ φ
  have hv : ContDiff ℝ 1 v := D.VEmbed.contDiff.comp (hφ.of_le (by simp))
  have ha : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl a) (hs h).1
  have hb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl b) (hs h).2
  obtain ⟨hu,hdu⟩ := h.ac hab
  have hh (t : ℝ) : HasDerivAt v (D.VEmbed (deriv φ t)) t :=
    D.VEmbed.hasFDerivAt.comp_hasDerivAt t ((hφ.differentiable (by simp) t).hasDerivAt)
  have hw := work_test hab hu hv (by simp [v,ha]) (by simp [v,hb]) hdu hh
  refine Eq.trans (integral_congr_ae ?_) hw
  filter_upwards [h.test hn] with t he
  simp only [v,Function.comp_apply,D.load_apply]
  rw [real_inner_comm (D.VEmbed (φ t)) (f t)]
  linarith only [he (φ t)]

theorem work_balance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u u' : ℝ → H} {P Q : ℝ → ℝ} {s t : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hdu : ∀ᵐ r ∂timeMeasure a b, HasDerivAt u (u' r) r)
    (hp : ContinuousOn P (Icc a b)) (hq : ContinuousOn Q (Icc a b))
    (he : ∀ᵐ r ∂timeMeasure a b, ⟪u r,u' r⟫ + Q r = P r)
    (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) :
    ‖u t‖^2 + 2 * (∫ r in Ioc s t, Q r) = ‖u s‖^2 + 2 * (∫ r in Ioc s t, P r) := by
  have hs : Icc s t ⊆ Icc a b := Icc_subset_Icc ha hb
  have hm : uIcc s t ⊆ uIcc a b := by
    rwa [uIcc_of_le hst,uIcc_of_le (ha.trans (hst.trans hb))]
  have hi := ((Energy.ac_inner_paths hu hu).mono hm).integral_deriv_eq_sub
  have hd : deriv (fun r => ⟪u r,u r⟫) =ᵐ[volume.restrict (Ioc s t)]
      (fun r => 2 * (P r - Q r)) := by
    have H := Energy.timeMeasure_Ioc_le ha hb
    filter_upwards [ae_mono H hdu,ae_mono H he] with r hr h
    rw [(hr.inner ℝ hr).deriv,real_inner_comm (u r)]
    linarith only [h]
  rw [intervalIntegral.integral_of_le hst,integral_congr_ae hd,integral_const_mul,
    integral_sub ((hp.mono hs).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hq.mono hs).integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
  linarith only [hi]


theorem Solution.balance (h : Solution D.VEmbed N a b x f w d g)
    (hn : Realizes D hd N) (hf : ContinuousOn f (Icc a b)) {s t : ℝ}
    (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) :
    ‖D.VEmbed (w t)‖^2 + 2 * (∫ r in Ioc s t, ‖(w r).val.snd‖^2) =
      ‖D.VEmbed (w s)‖^2 + 2 * (∫ r in Ioc s t, D.load (f r) (w r)) := by
  obtain ⟨hu,hdu⟩ := h.ac (ha.trans (hst.trans hb))
  refine work_balance (P := fun r => D.load (f r) (w r)) (Q := fun r => ‖(w r).val.snd‖^2)
    hu hdu ?_ ?_ ?_ ha hst hb
  · simp only [D.load_apply]
    exact hf.inner (D.VEmbed.continuous.comp_continuousOn h.continuous)
  · exact (D.graphDerivative.continuous.comp_continuousOn h.continuous).norm.pow 2
  · filter_upwards [h.test hn] with t ht
    specialize ht (w t)
    rw [real_inner_self_eq_norm_sq] at ht
    rw [D.load_apply,real_inner_comm (D.VEmbed (w t)) (f t)]
    simp only [Function.comp_apply]
    linarith only [ht,D.trilinear_skew hd (w t) (w t) (w t)]


open Pressure

theorem Solution.leray {hf : Continuous F}
    (h : Solution D.VEmbed N a b x (bodySlice D hf) w d g)
    (hn : Realizes D hd N) (hab : a < b) :
    D.LerayHopf (D.VEmbed x) F (D.VEmbed ∘ w) a b := by
  have hw : GraphWeak hd w (bodyLoad D hf) a b := h.graphWeak hn hab.le
  have hm := (Energy.Galerkin.continuous_memLp_two h.continuous).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hb (s : ℝ) (hs : a ≤ s) :
      D.GraphEnergyFrom (D.VEmbed ∘ w) w (bodyLoad D hf) 1 s b := by
    intro t ht
    rw [mul_one]
    exact (h.balance hn (bodySlice_continuous D hf).continuousOn hs ht.1 ht.2).le
  refine hw.lerayHopf_of_graph_body hm (ae_of_all _ fun _ => rfl) hab
    (congrArg D.VEmbed h.initial) (fun y =>
      (D.VEmbed.continuous.comp_continuousOn h.continuous).inner continuousOn_const)
    ⟨hb a le_rfl,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hb s hs.1.le

end NavierStokes.Strong
