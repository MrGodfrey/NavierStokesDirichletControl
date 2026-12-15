module

public import NavierStokes.Layers.CollarProfile

/-! # Integral-preserving truncation by a cutoff on the tail

Differentiating χ(δz)A(z) replaces the compensating bump in (trunc).
The correction is confined to the cutoff region.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) (P : D.TailProfile)
  (δ : ℝ) {z : ℝ}

theorem cutoff_deriv_smooth : ContDiff ℝ ∞ (deriv T.cutoff) :=
  ((show ContDiff ℝ ∞ T.cutoff from T.cutoff.contDiff).fderiv_right (by simp)).clm_apply (contDiff_const (c := (1:ℝ)))

def truncate : D.TailProfile where
  field z y := T.cutoff (δ*z) • P.field z y -
    (δ * deriv T.cutoff (δ*z)) • P.tail z y
  tail z y := T.cutoff (δ*z) • P.tail z y
  smooth := by
    have h : ContDiff ℝ ∞ (fun w : ℝ × Point d => δ*w.1) :=
      contDiff_const.mul contDiff_fst
    exact ((T.cutoff.contDiff.comp h).smul P.smooth).sub
      ((contDiff_const.mul (T.cutoff_deriv_smooth.comp h)).smul P.regular)
  regular := (T.cutoff.contDiff.comp (contDiff_const.mul contDiff_fst)).smul P.regular
  tangent z hz y hy := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      P.tangent z hz y hy,P.tail_tangent z hz y hy,mul_zero,mul_zero,sub_zero]
  tail_tangent z hz y hy := by
    rw [real_inner_smul_right,P.tail_tangent z hz y hy,mul_zero]
  radial z hz y hy := by
    have hc : HasDerivAt (fun t => T.cutoff (δ*t)) (δ * deriv T.cutoff (δ*z)) z := by
      have h := ((show ContDiff ℝ ∞ T.cutoff from T.cutoff.contDiff).differentiable (by simp) (δ*z)).hasDerivAt.comp z
        ((hasDerivAt_id' z).const_mul δ)
      simp [mul_comm] at h
      exact h
    have h := hc.smul (P.radial z hz y hy)
    rw [neg_sub,sub_eq_add_neg,add_comm,← smul_neg]
    exact h

theorem truncate_Q (z : ℝ) (y : Point d) :
    (T.truncate P δ).Q z y = T.cutoff (δ*z) * P.Q z y :=
  D.surfaceDiv_smul _ ((P.tail_smooth z).differentiable (by simp) y)

@[simp] theorem truncate_zero (y : Point d) : (T.truncate P δ).field 0 y = P.field 0 y := by
  have h : (T.cutoff : ℝ → ℝ) =ᶠ[𝓝 (0:ℝ)] fun _ => 1 := T.cutoff.eventuallyEq_one
  simp [truncate,h.self_of_nhds,h.deriv_eq]

@[simp] theorem truncate_tail_zero (y : Point d) : (T.truncate P δ).tail 0 y = P.tail 0 y := by
  simp [truncate,show T.cutoff 0 = 1 from T.cutoff.eventuallyEq_one.self_of_nhds]

@[simp] theorem truncate_Q_zero (y : Point d) : (T.truncate P δ).Q 0 y = P.Q 0 y := by
  rw [T.truncate_Q,mul_zero,show T.cutoff 0 = 1 from T.cutoff.eventuallyEq_one.self_of_nhds,
    one_mul]

theorem cutoff_off (h : T.radius / 2 < |z|) :
    (T.cutoff : ℝ → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [continuousAt_id.abs.eventually (lt_mem_nhds h)] with s hs
  exact T.cutoff.zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs]; exact le_of_lt hs)

theorem truncate_off (h : T.radius / 2 < |δ*z|) :
    (T.truncate P δ).field z = 0 ∧ (T.truncate P δ).tail z = 0 ∧
      (T.truncate P δ).Q z = 0 := by
  have hc := T.cutoff_off h
  have hq : (T.truncate P δ).Q z = 0 := by
    funext y
    rw [T.truncate_Q,hc.self_of_nhds,zero_mul]
    rfl
  refine ⟨?_,?_,hq⟩ <;> funext y <;> simp [truncate,hc.self_of_nhds,hc.deriv_eq]

theorem truncate_on (h : |δ*z| < T.radius / 2 / 2) :
    (T.truncate P δ).field z = P.field z ∧ (T.truncate P δ).tail z = P.tail z ∧
      (T.truncate P δ).Q z = P.Q z := by
  have hc : (T.cutoff : ℝ → ℝ) =ᶠ[𝓝 (δ*z)] fun _ => 1 := by
    filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds h)] with s hs
    exact T.cutoff.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact le_of_lt hs)
  have hq : (T.truncate P δ).Q z = P.Q z := by
    funext y
    rw [T.truncate_Q,hc.self_of_nhds,one_mul]
  refine ⟨?_,?_,hq⟩ <;> funext y <;> simp [truncate,hc.self_of_nhds,hc.deriv_eq]

end NavierStokes.Domain.TubeWidth
