module

public import NavierStokes.Layers.SmallTravel
import Mathlib.Tactic.Linarith

/-! # Pointwise transport estimate for an arbitrary outer flow -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {I : Set ℝ}
  {L : Family d}

theorem Decays.bounded {E : Type*} [NormedAddCommGroup E] {F : T.Sample I → E}
    (h : Decays F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖F s‖ ≤ C := by
  obtain ⟨p,hp,hk,he⟩ := h
  exact ⟨p.1,hp,fun s => (he s).trans (mul_le_of_le_one_right hp
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) s.zpos.le)))⟩

theorem Decays.scale_norm {E : Type*} [NormedAddCommGroup E] {F : T.Sample I → E}
    (h : Decays F) {C : ℝ} (hc : 0 ≤ C) : Decays (fun s => ‖F s‖ * C) :=
  h.factor hc fun _ => (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hc)).le

theorem Ordered.transport (h : T.Ordered I L) :
    ∀ᶠ p in rates, ∀ s : T.Sample I, ∀ M : ℝ, 0 ≤ M →
      ∀ Y : Point d → Point d, ContDiff ℝ ∞ Y →
        (∀ x ∈ closure D.carrier, ‖Y x‖ + ‖fderiv ℝ Y x‖ ≤ M) →
        (∀ x ∈ frontier D.carrier, |⟪D.normal x,Y x⟫| ≤ M * s.δ) →
        ‖fderiv ℝ (L s.δ s.t) s.x (Y s.x + L s.δ s.t s.x)‖ ≤
          major p s.z * (1+M) := by
  obtain ⟨a,ha,he⟩ := h.value.bounded
  obtain ⟨b,hb,hd⟩ := h.normal.bounded
  obtain ⟨u,v,hu,hv,huv⟩ := h.deriv
  have hw := ((hu.scale_norm (add_nonneg zero_le_one ha)).add
    ((hv.scale_norm (add_nonneg zero_le_one hb)).add (hv.weight.scale_norm zero_le_one))).eventually
  filter_upwards [hw] with p hp s M hM Y hY hB hN
  have h₁ := s.normal_bound hY hB hN
  have h₂ : ‖Y s.x‖ ≤ M :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hB _ (subset_closure s.inside))
  have h₃ := hp s
  rw [Real.norm_of_nonneg (by positivity),norm_smul,Real.norm_of_nonneg s.zpos.le] at h₃
  rw [huv]
  apply (norm_add_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h₃ (add_nonneg zero_le_one hM))
  rw [add_mul]
  refine add_le_add (((u s).le_opNorm _).trans ?_) ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      ((add_le_add h₂ (he s)).trans (by nlinarith))) (norm_nonneg _)
  · rw [norm_smul,inner_add_right,mul_add]
    have hh := mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add h₁ (hd s))) (norm_nonneg (v s))
    apply hh.trans
    have := s.zpos
    nlinarith [norm_nonneg (v s),mul_nonneg (norm_nonneg (v s)) (mul_nonneg hM hb),
      mul_nonneg (norm_nonneg (v s)) s.zpos.le]

theorem Regular.vanish (h : T.Regular L) (δ t : ℝ) {x : Point d} (hx : x ∉ T.core) :
    L δ t =ᶠ[𝓝 x] fun _ => 0 :=
  (T.core_compact.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy => h.off δ t _ hy

theorem Regular.gradient_off (h : T.Regular L) (δ t : ℝ) {x : Point d} (hx : x ∉ T.core) :
    fderiv ℝ (L δ t) x = 0 := by rw [(h.vanish δ t hx).fderiv_eq,fderiv_fun_const,Pi.zero_apply]

theorem Regular.thermal_off (h : T.Regular L) (δ t : ℝ) {x : Point d} (hx : x ∉ T.core)
    (hc : x ∈ D.carrier) : T.thermal (L δ) t x = 0 := by
  rw [thermal,D.vectorLaplace_eq _ hc,show (fun s => L δ s x) = fun _ => 0 from
    funext fun s => h.off _ _ _ hx,deriv_const',zero_sub,neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  have he : (fun y => fderiv ℝ (L δ t) y (axis i)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [T.core_compact.isClosed.isOpen_compl.eventually_mem hx] with y hy
    rw [h.gradient_off _ _ hy,zero_apply]
  rw [he.fderiv_eq,fderiv_fun_const,Pi.zero_apply,zero_apply]


theorem Ordered.estimates (h : T.Ordered I L)
    (hr : Decays (fun s : T.Sample I => T.thermal (L s.δ) s.t s.x)) :
    ∀ᶠ p in rates, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t ∈ I, ∀ x ∈ D.carrier,
      ‖L δ t x‖ + (Metric.infDist x (frontier D.carrier) + δ) * ‖fderiv ℝ (L δ t) x‖ ≤
        p.1 * envelope D p.2 δ x ∧
      ‖T.thermal (L δ) t x‖ ≤ p.1 * envelope D p.2 δ x ∧
      ∀ M : ℝ, 0 ≤ M → ∀ Y : Point d → Point d, ContDiff ℝ ∞ Y →
        (∀ y ∈ closure D.carrier, ‖Y y‖ + ‖fderiv ℝ Y y‖ ≤ M) →
        (∀ y ∈ frontier D.carrier, |⟪D.normal y,Y y⟫| ≤ M * δ) →
        ‖fderiv ℝ (L δ t) x (Y x + L δ t x)‖ ≤
          p.1 * (1+M) * envelope D p.2 δ x := by
  filter_upwards [h.size.eventually,h.transport,hr.eventually,rates_large 0,rates_pos]
    with p hs ht he hp hk δ hδ h1 t hti x hx
  by_cases hc : x ∈ T.core
  · let s : T.Sample I := ⟨δ,t,x,hδ,h1,hti,hx,hc⟩
    have hw := s.envelope_le hp hk
    refine ⟨(le_abs_self _).trans ((hs s).trans hw),(he s).trans hw,fun M hM Y hY hB hN => ?_⟩
    rw [mul_right_comm p.1]
    exact (ht s M hM Y hY hB hN).trans
      (mul_le_mul_of_nonneg_right hw (add_nonneg zero_le_one hM))
  have hn : 0 ≤ envelope D p.2 δ x := (Real.exp_pos _).le
  simp only [h.off _ _ _ hc,h.toRegular.gradient_off _ _ hc,h.toRegular.thermal_off _ _ hc hx,
    zero_apply,norm_zero,mul_zero,add_zero]
  exact ⟨mul_nonneg hp hn,mul_nonneg hp hn,fun _ hM _ _ _ _ =>
    mul_nonneg (mul_nonneg hp (add_nonneg zero_le_one hM)) hn⟩

end NavierStokes.Domain.TubeWidth
