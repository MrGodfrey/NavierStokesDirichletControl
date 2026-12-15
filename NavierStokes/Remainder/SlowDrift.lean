module

public import NavierStokes.Remainder.SlowDense
public import NavierStokes.Remainder.SlowPair
public import NavierStokes.Remainder.SlowForward
public import NavierStokes.Remainder.SlowExistence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Uniform form and mass bounds for the actual slow drift -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Linear.Background

open Domain

variable {d : ℕ} [NeZero d] {D : Domain d} (B : Background d) {t M L ε : ℝ}
  {v : D.VGraph} {q : D.Velocity} {W : Point d → Point d}

private theorem drift_smooth_pair (ha : D.SmoothSolenoidal (B.slice t))
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,B.slice t x⟫ = 0)
    (h : D.spatialBound 2 (B.slice t) M) (hM : 0 ≤ M)
    (hq : D.VAdjoint q = v) (hv : D.Represents v.val W) (hz : EqOn W 0 (frontier D.carrier)) :
    ⟪D.VEmbed v,B.forward D t v⟫ ≤ (1+3*M)*‖D.VEmbed v‖^2 ∧
    ⟪B.forward D t v,q⟫ ≤ (1+(1+d*(d+2):ℝ)*M)*‖v‖^2 + 2*M*‖D.VEmbed v‖*‖q‖ := by
  have hA := B.slice_smooth t
  obtain ⟨z,hr⟩ := smooth_dirichlet_graph (lieVelocity_smooth hA hv.1)
    (lieVelocity_solenoidal hA hv.1 ha (represents_solenoidal hv))
    (fun x hx => lieVelocity_zero hv.1 hz hx (ht x hx))
  let r (x : Point d) := fderiv ℝ (B.slice t) x (W x)
  have hc : Continuous r := (hA.continuous_fderiv (by simp)).clm_apply hv.1.continuous
  let p := (D.continuous_mem_bulk hc).toLp _
  have hp : ⇑p =ᵐ[D.bulk] r := (D.continuous_mem_bulk hc).coeFn_toLp
  have hpn : ‖p‖ ≤ M * ‖D.VEmbed v‖ := stretch_norm h hv.2.1 hp
  have he : B.forward D t v = D.VEmbed v - D.VEmbed z - p - p := by
    apply Lp.ext
    filter_upwards [B.forward_smooth_ae ha hv,hv.2.1,hr.2.1,hp,
      Lp.coeFn_sub (D.VEmbed v) (D.VEmbed z),
      Lp.coeFn_sub (D.VEmbed v - D.VEmbed z) p,
      Lp.coeFn_sub (D.VEmbed v - D.VEmbed z - p) p] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁,h₇,Pi.sub_apply,h₆,Pi.sub_apply,h₅,Pi.sub_apply,VEmbed_apply,VEmbed_apply,
      h₂,h₃,h₄,lieVelocity]
    unfold r
    abel
  rw [he]
  constructor
  · have hm := neg_le_abs _ |>.trans (lie_mass_bound hA ha ht h hv hr)
    have hs := (neg_le_abs _).trans ((abs_real_inner_le_norm p (D.VEmbed v)).trans
      (mul_le_mul_of_nonneg_right hpn (norm_nonneg _)))
    rw [real_inner_comm,inner_sub_left,inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq]
    linarith only [hm,hs]
  · have hm := (neg_le_abs _).trans (lie_pair_bound hA ha ht h hM hv hr hq)
    have hs := (neg_le_abs _).trans ((abs_real_inner_le_norm p q).trans
      (mul_le_mul_of_nonneg_right hpn (norm_nonneg _)))
    have hg : ⟪D.VEmbed v,q⟫ = ‖v‖^2 := by
      rw [real_inner_comm,← D.load_apply]
      change ⟪D.VAdjoint q,v⟫ = _
      rw [hq,real_inner_self_eq_norm_sq]
    rw [inner_sub_left,inner_sub_left,inner_sub_left,hg]
    linarith only [hm,hs]

theorem drift_pair (ha : D.SmoothSolenoidal (B.slice t))
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,B.slice t x⟫ = 0)
    (h : D.spatialBound 2 (B.slice t) M) (hM : 0 ≤ M)
    (hq : D.VAdjoint q = v) :
    ⟪D.VEmbed v,B.forward D t v⟫ ≤ (1+3*M)*‖D.VEmbed v‖^2 ∧
    ⟪B.forward D t v,q⟫ ≤ (1+(1+d*(d+2):ℝ)*M)*‖v‖^2 + 2*M*‖D.VEmbed v‖*‖q‖ := by
  obtain ⟨Q,hQ,hs⟩ := D.smooth_stokes_dense q
  have hv : Tendsto (D.VAdjoint ∘ Q) atTop (𝓝 v) :=
    hq ▸ (D.VAdjoint.continuous.tendsto _).comp hQ
  have hi := (D.VEmbed.continuous.tendsto _).comp hv
  have hb := ((B.forward D t).continuous.tendsto _).comp hv
  have he (n) := B.drift_smooth_pair ha ht h hM (rfl : D.VAdjoint (Q n) = _)
    (hs n).choose_spec.1 (hs n).choose_spec.2
  exact ⟨le_of_tendsto_of_tendsto (hi.inner (𝕜 := ℝ) hb) (tendsto_const_nhds.mul
    (hi.norm.pow 2)) (Eventually.of_forall fun n => (he n).1),
    le_of_tendsto_of_tendsto (hb.inner (𝕜 := ℝ) hQ)
      ((tendsto_const_nhds.mul (hv.norm.pow 2)).add
        ((tendsto_const_nhds.mul hi.norm).mul hQ.norm))
      (Eventually.of_forall fun n => (he n).2)⟩

end NavierStokes.Linear.Background
