module

public import NavierStokes.Layers.SmallTransport

/-! # Curvature amplitude and first normal Taylor remainder -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {I : Set ℝ}
  {A : Flow d} {f : Profile} {x : Point d}

theorem curvature_smooth (hs : ContDiff ℝ ∞ A.uncurry)
    (hz : ∀ t, ∀ x ∉ T.core, A t x = 0) :
    ContDiff ℝ ∞ (fun p : ℝ × Point d => T.curvature (A p.1) p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  by_cases hx : x ∈ T.tube
  · have hn := (T.inward_smooth hx).comp (f := Prod.snd) (t,x) contDiffAt_snd
    have hh := ((T.inward_smooth hx).fderiv_right (m := ∞) (by simp)).comp
      (f := Prod.snd) (t,x) contDiffAt_snd
    have hd := (Piola.tr (d := d)).toContinuousLinearMap.contDiff.contDiffAt.comp (t,x) hh
    exact ((contDiffAt_const (c := (2:ℝ))).smul ((spatial_smooth hs).contDiffAt.clm_apply hn)).add
      (hd.smul hs.contDiffAt)
  · have hm : x ∉ T.core := fun h => hx (T.core_subset h)
    apply (contDiffAt_const (c := (0:Point d))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (T.core_compact.isClosed.isOpen_compl.eventually_mem hm)]
      with p hp
    have he : A p.1 =ᶠ[𝓝 p.2] fun _ => 0 :=
      (T.core_compact.isClosed.isOpen_compl.eventually_mem hp).mono fun _ h => hz _ _ h
    simp [curvature,hz _ _ hp,he.fderiv_eq]

def bend (A : Flow d) (t : ℝ) := T.curvature (T.mainWeight (A t))

theorem bend_smooth (hs : ContDiff ℝ ∞ A.uncurry) : ContDiff ℝ ∞ (T.bend A).uncurry :=
  T.curvature_smooth (A := fun t => T.mainWeight (A t)) (T.mainWeight_family hs)
    fun _ _ hx => T.extend_zero (T.mainJet_capped _) hx

theorem curvature_tangent {b : Point d → Point d} (hb : ContDiff ℝ ∞ b)
    (hm : x ∈ T.tube) (he : (fun y => ⟪T.inward y,b y⟫) =ᶠ[𝓝 x] fun _ => 0) :
    ⟪T.inward x,T.curvature b x⟫ = 0 := by
  have hd := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (T.inward x)
  rw [fderiv_inner_apply ℝ ((T.inward_smooth hm).differentiableAt (by simp))
    (hb.differentiable (by simp) x),T.inward_const hm,inner_zero_left,fderiv_fun_const,
    Pi.zero_apply,zero_apply,add_zero] at hd
  have hz : ⟪T.inward x,b x⟫ = 0 := he.self_of_nhds
  rw [curvature,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    hd,hz,mul_zero,mul_zero,add_zero]

set_option maxHeartbeats 600000 in
theorem bend_tangent (hs : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (t : ℝ) (x : Point d) (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,T.bend A t x⟫ = 0 := by
  have hm := T.wall_subset hx
  have he : (fun y => ⟪T.inward y,T.mainWeight (A t) y⟫) =ᶠ[𝓝 x] fun _ => 0 :=
    (T.isOpen_tube.eventually_mem hm).mono fun y h => T.mainWeight_tangent (b := A t) (x := y) (ht t) h
  have hb : ContDiff ℝ ∞ (T.mainWeight (A t)) :=
    (T.mainWeight_family hs).comp ((contDiff_const (c := t)).prodMk contDiff_id)
  unfold bend
  rw [← neg_eq_zero,← inner_neg_left,← T.inward_wall hx]
  exact T.curvature_tangent (b := T.mainWeight (A t)) hb hm he

theorem normal_remainder (hi : IsCompact I) (hs : ContDiff ℝ ∞ A.uncurry)
    (hz : ∀ t, ∀ y ∈ frontier D.carrier, A t y = 0) (hf : Cell f) :
    Decays (fun s : T.Sample I => (f s.z s.angle * s.δ⁻¹) • A s.t s.x) := by
  obtain ⟨C,hC⟩ := (hi.prod T.core_compact).exists_bound_of_continuousOn
    (spatial_smooth hs).continuous.continuousOn
  apply (Decays.profile hf).weight.factor (le_max_left 0 C)
  intro s
  have hA : ContDiff ℝ ∞ (A s.t) := hs.comp (contDiff_const.prodMk contDiff_id)
  have h := s.travel (Y := A s.t) (C := max 0 C) (fun x _ => hA.differentiable (by simp) x)
    fun x hx => (hC (s.t,x) ⟨s.time,hx.1⟩).trans (le_max_right _ _)
  rw [hz _ _ (T.foot_mem s.tube),sub_zero,s.depth_eq] at h
  rw [norm_smul,norm_mul,norm_smul,Real.norm_of_nonneg s.zpos.le,
    Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le)]
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr s.pos.le))).trans
  apply le_of_eq
  have := s.pos
  field_simp

end NavierStokes.Domain.TubeWidth
