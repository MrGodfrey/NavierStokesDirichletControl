module

public import NavierStokes.Layers.SmallThermal
import Mathlib.Tactic.Module

/-! # Cancellation of the singular linear layer terms -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {I : Set ℝ}
  {A : Flow d} {f g : Profile}

structure Balanced (I : Set ℝ) (L : Family d) : Prop extends T.Ordered I L where
  heat : Decays (fun s : T.Sample I => T.thermal (L s.δ) s.t s.x)

namespace Balanced

variable {T} {L K : Family d}

theorem add (h : T.Balanced I L) (k : T.Balanced I K) : T.Balanced I (L + K) :=
  ⟨h.toOrdered.add k.toOrdered,(h.heat.add k.heat).congr fun s =>
    (T.thermal_sum (h.smooth _) (k.smooth _) _ s.inside).symm⟩

theorem zero : T.Balanced I 0 := by
  refine ⟨Ordered.zero,Decays.zero.congr fun s => ?_⟩
  simp [thermal,D.vectorLaplace_eq _ s.inside]

theorem sum {ι : Type} [Fintype ι] {L : ι → Family d} (h : ∀ j, T.Balanced I (L j)) :
    T.Balanced I (∑ j, L j) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i a hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Balanced

def coupled (A : Flow d) (f g : Profile) : Family d :=
  T.moving A f + fun δ => δ • T.moving (T.bend A) g δ

theorem coupled_balanced (hi : IsCompact I) (hA : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hf : Cell f) (hg : Cell g) (he : ∀ z θ, heat f z θ = 0)
    (hu : ∀ z θ, heat (radialTail f) z θ = 0) (hv : ∀ z θ, heat g z θ = dz f z θ) :
    T.Balanced I (T.coupled A f g) := by
  have hb := T.bend_smooth hA
  have ha := T.moving_ordered hi hA ht hf
  have hk := T.moving_ordered hi hb (T.bend_tangent hA ht) hg
  refine ⟨ha.add hk.delta,?_⟩
  have hm := T.mainWeight_family hb
  have hr := T.normal_remainder (A := fun t => T.mainWeight (T.bend A t) - T.bend A t)
    hi (hm.sub hb) (fun t x hx => sub_eq_zero.mpr (T.mainWeight_wall _ hx)) hf.dz_mem
  apply (((T.moving_heat hi hA hf).add (T.moving_first hi hb hg)).add hr).congr
  intro s
  rw [coupled,Pi.add_apply,T.thermal_sum (ha.smooth _) (hk.delta.smooth _) _ s.inside,
    T.thermal_smul (hk.smooth _) _ s.inside,he,hu,hv,Pi.sub_apply,zero_mul,zero_smul,
    zero_mul,zero_smul,smul_sub]
  abel

theorem first_balanced (hi : IsCompact I) (hA : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hf : Cell f) (he : ∀ z θ, heat f z θ = 0) :
    T.Balanced I (fun δ => δ • T.moving A f δ) := by
  have h := T.moving_ordered hi hA ht hf
  refine ⟨h.delta,(T.moving_first hi hA hf).congr fun s => ?_⟩
  rw [T.thermal_smul (h.smooth _) _ s.inside,he,zero_mul,zero_smul,sub_zero]

theorem second_balanced (hi : IsCompact I) (hA : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hf : Cell f) : T.Balanced I (fun δ => δ^2 • T.moving A f δ) := by
  have h := T.moving_ordered hi hA ht hf
  refine ⟨by simpa only [smul_smul,sq] using h.delta.delta,
    (T.moving_second hi hA hf).congr fun s => ?_⟩
  rw [T.thermal_smul (h.smooth _) _ s.inside,smul_smul,sq]

end NavierStokes.Domain.TubeWidth
