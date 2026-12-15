module

public import NavierStokes.Layers.SharpPeel
import Mathlib.Tactic.Module

/-! # Decomposition of the large gradient into its exact wall term and a bounded remainder -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {I : Set ℝ}
  {A : Flow d} {f : Profile} {L : Family d}

def Sample.rank (s : T.Sample I) (v : Point d) : Piola.End d :=
  (innerSL ℝ (T.inward s.x)).smulRight v

theorem Sample.rank_norm (s : T.Sample I) (v : Point d) : ‖s.rank v‖ ≤ ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖⟪T.inward s.x,z⟫ • v‖ ≤ _
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm _ _).trans (by rw [T.inward_norm s.tube,one_mul])) (norm_nonneg _)

theorem Decays.rank {v : T.Sample I → Point d} (h : Decays v) :
    Decays (fun s => s.rank (v s)) := h.of_le fun s => s.rank_norm _

theorem Decays.slow_gradient (hi : IsCompact I) (hs : ContDiff ℝ ∞ A.uncurry)
    (hf : Cell f) :
    Decays (fun s : T.Sample I => f s.z s.angle • fderiv ℝ (A s.t) s.x) :=
  (Decays.profile hf).times (A := fun t => fderiv ℝ (A t)) hi
    (spatial_smooth hs).continuous.continuousOn

theorem Decays.normal_difference (hi : IsCompact I) (hs : ContDiff ℝ ∞ A.uncurry)
    (hf : Cell f) :
    Decays (fun s : T.Sample I => (f s.z s.angle * s.δ⁻¹) • (A s.t s.x - A s.t (T.foot s.x))) := by
  obtain ⟨C,hC⟩ := (hi.prod T.core_compact).exists_bound_of_continuousOn
    (spatial_smooth hs).continuous.continuousOn
  apply (Decays.profile hf).weight.factor (le_max_left 0 C)
  intro s
  have h := s.travel (Y := A s.t) (C := max 0 C) (fun x _ =>
    (flow_slice hs s.t).differentiable (by simp) x)
    fun x hx => (hC (s.t,x) ⟨s.time,hx.1⟩).trans (le_max_right _ _)
  rw [s.depth_eq] at h
  rw [norm_smul,norm_mul,norm_smul,Real.norm_of_nonneg s.zpos.le,
    Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le)]
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr s.pos.le))).trans
  apply le_of_eq
  have := s.pos
  field_simp

def Sample.fast (s : T.Sample I) (A : Flow d) (f : Profile) :=
  s.rank ((dz f s.z s.angle * s.δ⁻¹) • A s.t (T.foot s.x))

theorem moving_gradient (hi : IsCompact I) (hs : ContDiff ℝ ∞ A.uncurry)
    (hf : Cell f) :
    Decays (fun s : T.Sample I => fderiv ℝ (T.moving A f s.δ s.t) s.x - s.fast A f) := by
  let u := fun t => T.mainWeight (A t)
  let v := fun t => T.tailWeight (A t)
  have hu : ContDiff ℝ ∞ u.uncurry := T.mainWeight_family hs
  have hv : ContDiff ℝ ∞ v.uncurry := T.tailWeight_family hs
  have ht := hf.radialTail_spec.1
  have h₁ := Decays.slow_gradient (T := T) hi hu hf
  have h₂ := (Decays.normal_difference (T := T) hi hu hf.dz_mem).rank
  have h₃ := (Decays.slow_gradient (T := T) hi hv ht).delta
  have h₄ := ((Decays.profile ht.dz_mem).times (T := T) (A := v) hi hv.continuous.continuousOn).rank
  apply (((h₁.add h₂).add h₃).add h₄).congr
  intro s
  have ha := (flow_slice hu s.t).contDiffAt (x := s.x)
  have hb := (flow_slice hv s.t).contDiffAt (x := s.x)
  have hd := (T.pulse_smooth s.tube ha hf s.δ s.angle).differentiableAt (by simp)
  have he := (T.pulse_smooth s.tube hb ht s.δ s.angle).differentiableAt (by simp)
  have eq : T.moving A f s.δ s.t =
      T.pulse s.δ (u s.t) f s.angle + s.δ • T.pulse s.δ (v s.t) (radialTail f) s.angle := rfl
  have hwall : u s.t (T.foot s.x) = A s.t (T.foot s.x) := T.mainWeight_wall _ (T.foot_mem s.tube)
  rw [hwall,eq,fderiv_add hd (he.const_smul _),fderiv_const_smul he]
  apply ContinuousLinearMap.ext
  intro z
  simp only [add_apply,sub_apply,smul_apply,Sample.fast,Sample.rank,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,T.pulse_deriv s.tube (ha.differentiableAt (by simp)) hf,
    T.pulse_deriv s.tube (hb.differentiableAt (by simp)) ht]
  unfold Sample.z
  rw [smul_add s.δ,smul_smul s.δ (dz (radialTail f) _ _ * _ * _),
    show s.δ * (dz (radialTail f) (T.depth s.x / s.δ) s.angle * s.δ⁻¹ * ⟪T.inward s.x,z⟫) =
      dz (radialTail f) (T.depth s.x / s.δ) s.angle * ⟪T.inward s.x,z⟫ by
        have := s.pos; field_simp]
  module

end NavierStokes.Domain.TubeWidth
