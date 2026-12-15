module

public import NavierStokes.Layers.QuantThermal
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


def slowHeat (A : Flow d) (f : Profile) (δ z θ : ℝ) (t : ℝ) (x : Point d) :=
  f z θ • ambientHeat (fun r => T.mainWeight (A r)) t x +
    (δ • (radialTail f z θ • ambientHeat (fun r => T.tailWeight (A r)) t x) -
      dz (radialTail f) z θ • T.curvature (T.tailWeight (A t)) x)

theorem thermal_ambient (A : Flow d) (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    T.thermal A t x = ambientHeat A t x := by
  rw [thermal,D.vectorLaplace_eq _ hx]; rfl

variable {f : Profile}

theorem moving_heat_eq (hA : ContDiff ℝ ∞ A.uncurry) (hf : Cell f)
    {I : Set ℝ} (s : T.Sample I) :
    T.thermal (T.moving A f s.δ) s.t s.x -
      ((heat f s.z s.angle * s.δ⁻¹ ^ 2) • T.mainWeight (A s.t) s.x -
        (dz f s.z s.angle * s.δ⁻¹) • T.bend A s.t s.x +
        (heat (radialTail f) s.z s.angle * s.δ⁻¹) • T.tailWeight (A s.t) s.x) =
      T.slowHeat A f s.δ s.z s.angle s.t s.x := by
  let u := fun t => T.mainWeight (A t)
  let v := fun t => T.tailWeight (A t)
  have hu : ContDiff ℝ ∞ u.uncurry := T.mainWeight_family hA
  have hv : ContDiff ℝ ∞ v.uncurry := T.tailWeight_family hA
  have uz (t) : ∀ x ∉ T.core, u t x = 0 := fun _ hx => T.extend_zero (T.mainJet_capped _) hx
  have vz (t) : ∀ x ∉ T.core, v t x = 0 := fun _ hx => T.extend_zero (T.tailJet_capped _) hx
  have ht := hf.radialTail_spec.1
  have hr := T.running_smooth hu uz hf s.δ
  have hw := T.running_smooth hv vz ht s.δ
  have he : T.moving A f s.δ = T.running s.δ u f + s.δ • T.running s.δ v (radialTail f) := rfl
  rw [he,T.thermal_sum (B := s.δ • T.running s.δ v (radialTail f)) hr
    ((contDiff_const (c := s.δ)).smul hw) _ s.inside,T.thermal_smul hw _ s.inside,
    T.running_heat s.tube s.inside hu hf,T.running_heat s.tube s.inside hv ht]
  unfold slowHeat bend Sample.z Sample.angle u v
  simp only [T.thermal_ambient _ _ s.inside]
  simp only [smul_add,smul_sub,smul_smul]
  have h := s.pos
  rw [show ∀ r : ℝ, s.δ * (r * s.δ⁻¹ ^ 2) = r * s.δ⁻¹ from fun r => by field_simp,
    show ∀ r : ℝ, s.δ * (r * s.δ⁻¹) = r from fun r => by field_simp]
  abel

theorem moving_heat_quant (hf : Cell f) :
    T.QuantDecay 3 (fun A s => T.thermal (T.moving A f s.δ) s.t s.x -
      ((heat f s.z s.angle * s.δ⁻¹ ^ 2) • T.mainWeight (A s.t) s.x -
        (dz f s.z s.angle * s.δ⁻¹) • T.bend A s.t s.x +
        (heat (radialTail f) s.z s.angle * s.δ⁻¹) • T.tailWeight (A s.t) s.x)) := by
  obtain ⟨C,hC,h⟩ := T.weight_bounds 2
  obtain ⟨K,hK,hk⟩ := T.curvature_core_bound 0
  have hu : T.QuantDecay 3 (fun A s => f s.z s.angle •
      T.thermal (fun t => T.mainWeight (A t)) s.t s.x) := by
    apply QuantDecay.times (Decays.profile hf) (show 0 ≤ (1+d : ℝ)*C by positivity)
    intro A B ha hB hb s
    rw [mul_assoc]
    exact T.thermal_bound (A := fun t => T.mainWeight (A t)) (T.mainWeight_family ha)
      (h ha hB hb).1 _ s.inside
  have ht := hf.radialTail_spec.1
  have hv : T.QuantDecay 3 (fun A s => radialTail f s.z s.angle •
      T.thermal (fun t => T.tailWeight (A t)) s.t s.x) := by
    apply QuantDecay.times (Decays.profile ht) (show 0 ≤ (1+d : ℝ)*C by positivity)
    intro A B ha hB hb s
    rw [mul_assoc]
    exact T.thermal_bound (A := fun t => T.tailWeight (A t)) (T.tailWeight_family ha)
      (h ha hB hb).2.1 _ s.inside
  have hw : T.QuantDecay 3 (fun A s => dz (radialTail f) s.z s.angle •
      T.curvature (T.tailWeight (A s.t)) s.x) := by
    apply QuantDecay.times (Decays.profile ht.dz_mem) (mul_nonneg hK hC)
    intro A B ha hB hb s
    rw [mul_assoc]
    exact (hk (A := fun t => T.tailWeight (A t)) (T.tailWeight_family ha)
      (fun z hz => ((h ha hB hb).2.1 z hz).lower (by decide))
      (s.t,s.x) (subset_closure s.inside) s.core).base
  apply (hu.add (hv.delta.sub hw)).congr
  intro A ha s
  rw [T.moving_heat_eq ha hf s,slowHeat,T.thermal_ambient _ _ s.inside,
    T.thermal_ambient _ _ s.inside]

end NavierStokes.Domain.TubeWidth
