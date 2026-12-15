module

public import NavierStokes.Layers.QuantMoving
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}

variable {f : Profile}

theorem moving_first_quant (hf : Cell f) :
    T.QuantDecay 3 (fun A s => s.δ • T.thermal (T.moving A f s.δ) s.t s.x -
      (heat f s.z s.angle * s.δ⁻¹) • T.mainWeight (A s.t) s.x) := by
  obtain ⟨C,hC,h⟩ := T.weight_bounds 2
  have hv : T.QuantDecay 3 (fun A s => heat (radialTail f) s.z s.angle • T.tailWeight (A s.t) s.x) := by
    apply QuantDecay.times (Decays.profile hf.radialTail_spec.1.heat_mem) hC
    intro A B ha hB hb s
    exact ((h ha hB hb).2.1 (s.t,s.x) (subset_closure s.inside)).base
  have hu : T.QuantDecay 3 (fun A s => dz f s.z s.angle • T.bend A s.t s.x) := by
    apply QuantDecay.times (Decays.profile hf.dz_mem) hC
    intro A B ha hB hb s
    exact ((h ha hB hb).2.2 (s.t,s.x) (subset_closure s.inside)).base
  apply (((T.moving_heat_quant hf).delta.add hv).sub hu).congr
  intro A _ s
  simp only [smul_sub,smul_add,smul_smul]
  have h := s.pos
  rw [show s.δ * (heat f s.z s.angle * s.δ⁻¹ ^ 2) = heat f s.z s.angle * s.δ⁻¹ by field_simp,
    show s.δ * (dz f s.z s.angle * s.δ⁻¹) = dz f s.z s.angle by field_simp,
    show s.δ * (heat (radialTail f) s.z s.angle * s.δ⁻¹) = heat (radialTail f) s.z s.angle by
      field_simp]
  abel

theorem moving_second_quant (hf : Cell f) :
    T.QuantDecay 3 (fun A s => s.δ • s.δ • T.thermal (T.moving A f s.δ) s.t s.x) := by
  obtain ⟨C,hC,h⟩ := T.weight_bounds 2
  have hu : T.QuantDecay 3 (fun A s => heat f s.z s.angle • T.mainWeight (A s.t) s.x) := by
    apply QuantDecay.times (Decays.profile hf.heat_mem) hC
    intro A B ha hB hb s
    exact ((h ha hB hb).1 (s.t,s.x) (subset_closure s.inside)).base
  apply ((T.moving_first_quant hf).delta.add hu).congr
  intro A _ s
  rw [smul_sub,smul_smul s.δ (heat f s.z s.angle * s.δ⁻¹),
    show s.δ * (heat f s.z s.angle * s.δ⁻¹) = heat f s.z s.angle by
      have := s.pos; field_simp,sub_add_cancel]

theorem moving_heat_bound (hf : Cell f) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {A : Flow d} {B : ℝ},
      ContDiff ℝ ∞ A.uncurry → 0 ≤ B → OnClosure D 3 A.uncurry B →
        ∀ {I : Set ℝ} (s : T.Sample I), ‖T.thermal (T.moving A f s.δ) s.t s.x -
      ((heat f s.z s.angle * s.δ⁻¹ ^ 2) • T.mainWeight (A s.t) s.x -
        (dz f s.z s.angle * s.δ⁻¹) • T.bend A s.t s.x +
        (heat (radialTail f) s.z s.angle * s.δ⁻¹) • T.tailWeight (A s.t) s.x)‖ ≤
          C*B*Real.exp (-c*s.z) :=
  (T.moving_heat_quant hf).result

theorem moving_first_bound (hf : Cell f) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {A : Flow d} {B : ℝ},
      ContDiff ℝ ∞ A.uncurry → 0 ≤ B → OnClosure D 3 A.uncurry B →
        ∀ {I : Set ℝ} (s : T.Sample I), ‖s.δ • T.thermal (T.moving A f s.δ) s.t s.x -
      (heat f s.z s.angle * s.δ⁻¹) • T.mainWeight (A s.t) s.x‖ ≤
          C*B*Real.exp (-c*s.z) :=
  (T.moving_first_quant hf).result

theorem moving_second_bound (hf : Cell f) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {A : Flow d} {B : ℝ},
      ContDiff ℝ ∞ A.uncurry → 0 ≤ B → OnClosure D 3 A.uncurry B →
        ∀ {I : Set ℝ} (s : T.Sample I), ‖s.δ • s.δ • T.thermal (T.moving A f s.δ) s.t s.x‖ ≤
          C*B*Real.exp (-c*s.z) :=
  (T.moving_second_quant hf).result


end NavierStokes.Domain.TubeWidth
