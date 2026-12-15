module

public import NavierStokes.Layers.SmallCurvature
import Mathlib.Tactic.Module

/-! # Heat remainders for separated profiles -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {I : Set ℝ}
  {A B : Flow d} {f : Profile} {x : Point d}

theorem thermal_add (hA : ContDiff ℝ ∞ A.uncurry) (hB : ContDiff ℝ ∞ B.uncurry)
    (t : ℝ) (hx : x ∈ D.carrier) (r : ℝ) :
    T.thermal (r • A + B) t x = r • T.thermal A t x + T.thermal B t x := by
  have ht {C : Flow d} (h : ContDiff ℝ ∞ C.uncurry) :
      DifferentiableAt ℝ (fun s => C s x) t :=
    (h.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) _
  have hs {C : Flow d} (h : ContDiff ℝ ∞ C.uncurry) : ContDiff ℝ ∞ (C t) :=
    h.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have he := (((ht hA).hasDerivAt.const_smul r).add (ht hB).hasDerivAt).deriv
  unfold thermal
  change deriv (r • (fun s => A s x) + (fun s => B s x)) t -
    D.vectorLaplace (r • A t + B t) x = _
  rw [he,D.vectorLaplace_smul_add (hs hA).contDiffOn (hs hB).contDiffOn (subset_closure hx)]
  module

theorem thermal_sum (hA : ContDiff ℝ ∞ A.uncurry) (hB : ContDiff ℝ ∞ B.uncurry)
    (t : ℝ) (hx : x ∈ D.carrier) :
    T.thermal (A+B) t x = T.thermal A t x + T.thermal B t x := by
  simpa only [one_smul] using T.thermal_add hA hB t hx 1

theorem thermal_smul (hA : ContDiff ℝ ∞ A.uncurry) (t : ℝ) (hx : x ∈ D.carrier) (r : ℝ) :
    T.thermal (r • A) t x = r • T.thermal A t x := by
  have hz : T.thermal 0 t x = 0 := by simp [thermal,D.vectorLaplace_eq _ hx]
  simpa only [hz,add_zero] using T.thermal_add (B := 0) hA contDiff_const t hx r

def ambientHeat (A : Flow d) (t : ℝ) (x : Point d) :=
  deriv (fun s => A s x) t -
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (A t) y (axis i)) x (axis i)

theorem ambientHeat_smooth (hA : ContDiff ℝ ∞ A.uncurry) :
    ContDiff ℝ ∞ (ambientHeat A).uncurry := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Point d => fun s => A s p.2)) :=
    hA.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  apply ((h.fderiv contDiff_fst (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := (1:ℝ)))).sub
  apply ContDiff.sum
  intro i _
  exact (spatial_smooth (A := fun t x => fderiv ℝ (A t) x (axis i))
    ((spatial_smooth hA).clm_apply contDiff_const)).clm_apply contDiff_const

theorem thermal_lower (hi : IsCompact I) (hA : ContDiff ℝ ∞ A.uncurry) (hf : Cell f) :
    Decays (fun s : T.Sample I => f s.z s.angle • T.thermal A s.t s.x) := by
  apply ((Decays.profile hf).times (A := ambientHeat A) hi
    (ambientHeat_smooth hA).continuous.continuousOn).congr
  intro s
  rw [thermal,D.vectorLaplace_eq _ s.inside]
  rfl

theorem scaled_heat (hi : IsCompact I) (hA : ContDiff ℝ ∞ A.uncurry)
    (hz : ∀ t, ∀ y ∉ T.core, A t y = 0) (hf : Cell f) :
    Decays (fun s : T.Sample I => s.δ • T.thermal (T.running s.δ A f) s.t s.x -
      (heat f s.z s.angle * s.δ⁻¹) • A s.t s.x) := by
  have hk := (Decays.profile hf.dz_mem).times (T := T) (A := fun t => T.curvature (A t)) hi
    (T.curvature_smooth hA hz).continuous.continuousOn
  apply ((T.thermal_lower hi hA hf).delta.sub hk).congr
  intro s
  rw [T.running_heat s.tube s.inside hA hf]
  change _ = s.δ • ((heat f s.z s.angle * s.δ⁻¹^2) • A s.t s.x -
      (dz f s.z s.angle * s.δ⁻¹) • T.curvature (A s.t) s.x +
      f s.z s.angle • T.thermal A s.t s.x) - _
  simp only [smul_add,smul_sub,smul_smul]
  rw [
    show s.δ * (heat f s.z s.angle * s.δ⁻¹ ^ 2) = heat f s.z s.angle * s.δ⁻¹ by
      have := s.pos; field_simp,
    show s.δ * (dz f s.z s.angle * s.δ⁻¹) = dz f s.z s.angle by
      have := s.pos; field_simp]
  abel


theorem moving_heat (hi : IsCompact I) (hA : ContDiff ℝ ∞ A.uncurry) (hf : Cell f) :
    Decays (fun s : T.Sample I => T.thermal (T.moving A f s.δ) s.t s.x -
      ((heat f s.z s.angle * s.δ⁻¹ ^ 2) • T.mainWeight (A s.t) s.x -
        (dz f s.z s.angle * s.δ⁻¹) • T.bend A s.t s.x +
        (heat (radialTail f) s.z s.angle * s.δ⁻¹) • T.tailWeight (A s.t) s.x)) := by
  let u := fun t => T.mainWeight (A t)
  let v := fun t => T.tailWeight (A t)
  have hu : ContDiff ℝ ∞ u.uncurry := T.mainWeight_family hA
  have hv : ContDiff ℝ ∞ v.uncurry := T.tailWeight_family hA
  have uz (t) : ∀ x ∉ T.core, u t x = 0 := fun _ hx => T.extend_zero (T.mainJet_capped _) hx
  have vz (t) : ∀ x ∉ T.core, v t x = 0 := fun _ hx => T.extend_zero (T.tailJet_capped _) hx
  have ht := hf.radialTail_spec.1
  apply ((T.thermal_lower hi hu hf).add (T.scaled_heat hi hv vz ht)).congr
  intro s
  have hr := T.running_smooth hu uz hf s.δ
  have hw := T.running_smooth hv vz ht s.δ
  have he : T.moving A f s.δ = T.running s.δ u f + s.δ • T.running s.δ v (radialTail f) := rfl
  rw [he,T.thermal_sum (B := s.δ • T.running s.δ v (radialTail f)) hr ((contDiff_const (c := s.δ)).smul hw) _ s.inside,
    T.thermal_smul hw _ s.inside,T.running_heat s.tube s.inside hu hf]
  unfold bend Sample.z Sample.angle
  unfold u v
  abel

theorem moving_first (hi : IsCompact I) (hA : ContDiff ℝ ∞ A.uncurry) (hf : Cell f) :
    Decays (fun s : T.Sample I => s.δ • T.thermal (T.moving A f s.δ) s.t s.x -
      (heat f s.z s.angle * s.δ⁻¹) • T.mainWeight (A s.t) s.x) := by
  have hv := (Decays.profile hf.radialTail_spec.1.heat_mem).times (T := T)
    (A := fun t => T.tailWeight (A t)) hi (T.tailWeight_family hA).continuous.continuousOn
  have hu := (Decays.profile hf.dz_mem).times (T := T)
    (A := T.bend A) hi (T.bend_smooth hA).continuous.continuousOn
  apply (((T.moving_heat hi hA hf).delta.add hv).sub hu).congr
  intro s
  simp only [smul_sub,smul_add,smul_smul]
  have h := s.pos
  rw [show s.δ * (heat f s.z s.angle * s.δ⁻¹ ^ 2) = heat f s.z s.angle * s.δ⁻¹ by field_simp,
    show s.δ * (dz f s.z s.angle * s.δ⁻¹) = dz f s.z s.angle by field_simp,
    show s.δ * (heat (radialTail f) s.z s.angle * s.δ⁻¹) = heat (radialTail f) s.z s.angle by
      field_simp]
  abel

theorem moving_second (hi : IsCompact I) (hA : ContDiff ℝ ∞ A.uncurry) (hf : Cell f) :
    Decays (fun s : T.Sample I => s.δ • s.δ • T.thermal (T.moving A f s.δ) s.t s.x) := by
  have hu := (Decays.profile hf.heat_mem).times (T := T)
    (A := fun t => T.mainWeight (A t)) hi (T.mainWeight_family hA).continuous.continuousOn
  apply ((T.moving_first hi hA hf).delta.add hu).congr
  intro s
  rw [smul_sub,smul_smul s.δ (heat f s.z s.angle * s.δ⁻¹),
    show s.δ * (heat f s.z s.angle * s.δ⁻¹) = heat f s.z s.angle by
      have := s.pos; field_simp,sub_add_cancel]

end NavierStokes.Domain.TubeWidth
