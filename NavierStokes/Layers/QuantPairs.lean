module

public import NavierStokes.Layers.QuantOrders
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


variable {f g : Profile}

theorem moving_smooth (hA : ContDiff ℝ ∞ A.uncurry) (hf : Cell f) (δ : ℝ) :
    ContDiff ℝ ∞ (T.moving A f δ).uncurry := by
  have hu := T.running_smooth (A := fun t => T.mainWeight (A t)) (T.mainWeight_family hA)
    (fun _ _ hx => T.extend_zero (T.mainJet_capped _) hx) hf δ
  have hv := T.running_smooth (A := fun t => T.tailWeight (A t)) (T.tailWeight_family hA)
    (fun _ _ hx => T.extend_zero (T.tailJet_capped _) hx) hf.radialTail_spec.1 δ
  exact hu.add ((contDiff_const (c := δ)).smul hv)

theorem normal_quant (hf : Cell f) :
    T.QuantDecay 2 (fun A s => (f s.z s.angle * s.δ⁻¹) •
      (T.mainWeight (A s.t) s.x - A s.t s.x)) := by
  obtain ⟨C,hC,hc⟩ := T.weight_differences
  apply QuantDecay.factor (Decays.profile hf).weight (show 0 ≤ C+1 by positivity)
  intro A B ha hB hb s
  have ht := T.weight_travel (B := B) s ha (fun z hz => (hb z hz).lower (by decide))
  have h := (norm_sub_le_norm_sub_add_norm_sub (T.mainWeight (A s.t) s.x)
    (A s.t (T.foot s.x)) (A s.t s.x))
  rw [norm_sub_rev (A s.t (T.foot s.x))] at h
  have hk := h.trans (add_le_add (hc ha hB hb s).1 ht)
  rw [s.depth_eq] at hk
  rw [norm_smul,norm_mul,norm_smul,Real.norm_of_nonneg s.zpos.le,
    Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le)]
  apply (mul_le_mul_of_nonneg_left hk (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr s.pos.le))).trans
  apply le_of_eq
  have := s.pos
  field_simp

theorem coupled_balanced_bound (hf : Cell f) (hg : Cell g) (he : ∀ z θ, heat f z θ = 0)
    (hu : ∀ z θ, heat (radialTail f) z θ = 0) (hv : ∀ z θ, heat g z θ = dz f z θ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {A : Flow d} {B : ℝ},
      ContDiff ℝ ∞ A.uncurry → 0 ≤ B → OnClosure D 4 A.uncurry B →
        ∀ {I : Set ℝ} (s : T.Sample I),
          ‖T.thermal (T.coupled A f g s.δ) s.t s.x‖ ≤ C*B*Real.exp (-c*s.z) := by
  suffices h : T.QuantDecay 4 (fun A s => T.thermal (T.coupled A f g s.δ) s.t s.x) from h.result
  apply (((T.moving_heat_quant hf).lift.add (T.moving_first_quant hg).bend).add
    (T.normal_quant hf.dz_mem).bend.lift).congr
  intro A ha s
  have h := T.moving_smooth (T.bend_smooth ha) hg s.δ
  rw [coupled,Pi.add_apply,T.thermal_sum (B := s.δ • T.moving (T.bend A) g s.δ)
    (T.moving_smooth ha hf s.δ) ((contDiff_const (c := s.δ)).smul h) _ s.inside,
    T.thermal_smul h _ s.inside,he,hu,hv,zero_mul,zero_smul,zero_mul,zero_smul,smul_sub]
  abel

end NavierStokes.Domain.TubeWidth
