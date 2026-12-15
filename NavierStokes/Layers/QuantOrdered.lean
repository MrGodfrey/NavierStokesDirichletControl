module

public import NavierStokes.Layers.QuantPhase
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


open ContinuousLinearMap
variable {f : Profile}

theorem quant_moving_gradient (ha : ContDiff ℝ ∞ A.uncurry) (hf : Cell f)
    {I : Set ℝ} (s : T.Sample I) (w : Point d) :
    fderiv ℝ (T.moving A f s.δ s.t) s.x w =
      T.slowGrad A f s.δ s.z s.angle s.t s.x w +
        (s.δ⁻¹ * ⟪T.inward s.x,w⟫) • (dz f s.z s.angle • T.mainWeight (A s.t) s.x) := by
  have hm := flow_slice (A := fun t => T.mainWeight (A t)) (T.mainWeight_family ha) s.t
  have hb := flow_slice (A := fun t => T.tailWeight (A t)) (T.tailWeight_family ha) s.t
  have hg := hf.radialTail_spec.1
  have hu := (T.pulse_smooth s.tube hm.contDiffAt hf s.δ s.angle).differentiableAt (by simp)
  have hv := (T.pulse_smooth s.tube hb.contDiffAt hg s.δ s.angle).differentiableAt (by simp)
  change fderiv ℝ (T.pulse s.δ (T.mainWeight (A s.t)) f s.angle +
      s.δ • T.pulse s.δ (T.tailWeight (A s.t)) (radialTail f) s.angle) s.x w = _
  rw [fderiv_add hu (hv.const_smul _),fderiv_const_smul hv,add_apply,
    smul_apply,T.pulse_deriv s.tube (hm.differentiable (by simp) _) hf,
    T.pulse_deriv s.tube (hb.differentiable (by simp) _) hg]
  simp only [slowGrad,normalOp,add_apply,smul_apply,smulRight_apply,
    innerSL_apply_apply,(T.director_eq s.core).self_of_nhds,Sample.z,smul_add,smul_smul]
  rw [show ∀ r a : ℝ, s.δ * (r * s.δ⁻¹ * a) = r * a from fun r a => by
    have := s.pos; field_simp]
  module

theorem moving_ordered_bound (hf : Cell f) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {A : Flow d} {B : ℝ},
      ContDiff ℝ ∞ A.uncurry → 0 ≤ B → OnClosure D 2 A.uncurry B →
      (∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0) →
      ∀ {I : Set ℝ} (s : T.Sample I),
        ‖T.moving A f s.δ s.t s.x‖ ≤ C*B*Real.exp (-c*s.z) ∧
        ‖s.δ⁻¹ * ⟪T.inward s.x,T.moving A f s.δ s.t s.x⟫‖ ≤ C*B*Real.exp (-c*s.z) ∧
        ‖T.slowGrad A f s.δ s.z s.angle s.t s.x‖ ≤ C*B*Real.exp (-c*s.z) ∧
        ‖dz f s.z s.angle • T.mainWeight (A s.t) s.x‖ ≤ C*B*Real.exp (-c*s.z) ∧
        ∀ w, fderiv ℝ (T.moving A f s.δ s.t) s.x w =
          T.slowGrad A f s.δ s.z s.angle s.t s.x w +
            (s.δ⁻¹ * ⟪T.inward s.x,w⟫) • (dz f s.z s.angle • T.mainWeight (A s.t) s.x) := by
  obtain ⟨C,hC,h⟩ := T.weight_bounds 1
  obtain ⟨K,c,hK,hc,hg⟩ := T.slowGrad_bound hf 0
  obtain ⟨p,hp,hq,hc',h₁,h₂,h₃⟩ := ((rates_large 0).and (rates_pos.and ((rates_small hc).and
    (hf.exp_bound.and (hf.radialTail_spec.1.exp_bound.and hf.dz_mem.exp_bound))))).exists
  let M := p.1*C
  have hM : 0 ≤ M := mul_nonneg hp hC
  refine ⟨M+M+K,p.2,by positivity,hq,?_⟩
  intro A B ha hB hb ht I s
  have hx := subset_closure s.inside
  have hl := ((h ha hB hb).1 (s.t,s.x) hx).base
  have hr := ((h ha hB hb).2.1 (s.t,s.x) hx).base
  have hs {a : ℝ} {v : Point d} (hh : ‖a‖ ≤ major p s.z) (hv : ‖v‖ ≤ C*B) :
      ‖a • v‖ ≤ M*B*Real.exp (-p.2*s.z) := by
    rw [norm_smul]
    apply (mul_le_mul hh hv (norm_nonneg _) ((norm_nonneg _).trans hh)).trans
    unfold major M
    exact le_of_eq (by ring)
  have hu := hs (h₁ _ s.zpos.le s.angle) hl
  have hv := hs (h₂ _ s.zpos.le s.angle) hr
  have hw := hs (h₃ _ s.zpos.le s.angle) hl
  have hm {r : ℝ} (he : r ≤ M+M+K) : r*B*Real.exp (-p.2*s.z) ≤
      (M+M+K)*B*Real.exp (-p.2*s.z) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hB) (Real.exp_pos _).le
  have he : T.moving A f s.δ s.t s.x = f s.z s.angle • T.mainWeight (A s.t) s.x +
      s.δ • (radialTail f s.z s.angle • T.tailWeight (A s.t) s.x) := rfl
  refine ⟨?_,?_,?_,hw.trans (hm (by linarith)),T.quant_moving_gradient ha hf s⟩
  · rw [he]
    apply (norm_add_le _ _).trans
    apply (add_le_add hu (le_trans ?_ hv)).trans
    · rw [← add_mul,← add_mul]
      exact hm (by linarith)
    rw [norm_smul,Real.norm_of_nonneg s.pos.le]
    exact mul_le_of_le_one_left (norm_nonneg _) s.small
  · rw [he,inner_add_right,real_inner_smul_right,T.mainWeight_tangent (ht _) s.tube,
      mul_zero,zero_add,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ s.pos.ne',one_mul]
    apply (norm_inner_le_norm _ _).trans
    rw [T.inward_norm s.tube,one_mul]
    exact hv.trans (hm (by linarith))
  · apply (hg ha hB hb s.pos s.small s.zpos.le s.angle s.t s.x hx).base.trans
    apply le_trans _ (hm (r := K) (by linarith))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc') s.zpos.le)) (mul_nonneg hK hB)

end NavierStokes.Domain.TubeWidth
