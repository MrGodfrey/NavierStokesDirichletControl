module

public import NavierStokes.Layers.SmallAssemble
import Mathlib.Tactic.Module

/-! # The full linear boundary layer of §10.3 with uniform physical estimates -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} [NeZero d]

theorem small_response (D : Domain d) {a b : ℝ} (_hab : a < b)
    {ι J : Type} [Fintype ι] [Fintype J] (n : ι → ℕ)
    (A : ι → ℝ → Point d → Point d) (hn : ∀ i, 0 < n i)
    (hs : ∀ i, ContDiff ℝ ∞ (Function.uncurry (A i)))
    (ht : ∀ i t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,A i t x⟫ = 0)
    (c : FourierSum d J)
    (hc : ∀ j t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,c.F j t x⟫ = 0) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Nonempty (SmallResponse D a b n A c δ C κ) := by
  obtain ⟨T⟩ := D.tubeWidth_exists
  let Z := {t | t ∈ Icc a b ∧ (∀ i, A i t = 0) ∧ ∀ j, c.F j t = 0}
  have hZ : Z ⊆ Icc a b := fun _ h => h.1
  choose L R hL hR using fun i => T.cosine_patch hZ (hs i) (ht i)
    (fun _ h => h.2.1 i) (hn i)
  have hV (j : J) := T.patch_vent (I := Icc a b) (Z := Z) isCompact_Icc (c.smooth j)
    (hc j) (fun _ h => h.2.2 j) (c.trig j)
  have hW (j : J) := T.second_balanced (I := Icc a b) isCompact_Icc (c.smooth j)
    (hc j) (c.trig j).vent_mem
  let U := (∑ i, L i) + ∑ j, (fun δ : ℝ => δ^2 • T.moving (c.F j) (vent (c.g j)) δ)
  let B := ∑ i, R i
  have hu : T.Balanced (Icc a b) U := (Balanced.sum hL).add (Balanced.sum hW)
  have hp := (Patch.sum hR).add (Patch.sum hV)
  rw [Finset.sum_const_zero,add_zero] at hp
  have hwall (δ t) (hti : t ∈ Icc a b) (x) (hx : x ∈ frontier D.carrier) :
      cosineSum n A t (t/δ^2) x + B δ t x + δ^2 • c.eval t (t/δ^2) x + U δ t x = 0 := by
    have he := hp.wall δ t hti x hx
    change U δ t x + B δ t x = _ at he
    simp only [Pi.add_apply,Finset.sum_apply,neg_smul,Finset.sum_neg_distrib,
      mul_smul,← Finset.smul_sum] at he
    rw [show U δ t x = _ from eq_sub_of_add_eq he]
    unfold cosineSum FourierSum.eval
    abel
  obtain ⟨M,hM,hm⟩ := hp.outer.small
  have hs' := hu.toOrdered.estimates hu.heat
  obtain ⟨p,he,hm',h₁,h₂⟩ := (hs'.and ((rates_large M).and
    ((rates_large 1).and rates_pos))).exists
  refine ⟨p.1,p.2,zero_lt_one.trans_le h₁,h₂,fun δ hδ h1 => ?_⟩
  obtain ⟨H,hH⟩ := hp.outer.data δ
  change H.R = B δ at hH
  refine ⟨⟨U δ,H.R,H.P,hu.smooth _,H.field,H.pressure,?_,?_,H.grad,?_,
    fun t _ x hx => hp.div _ hδ _ _ hx,H.sol,?_,?_,?_,?_⟩⟩
  · intro t hti ha hb x hx
    rw [hH]
    exact hp.zero δ t ⟨hti,ha,hb⟩ x hx
  · intro t hti x hx
    rw [hH]
    exact hwall δ t hti x hx
  · intro t hti x hx
    exact laplace_of_gradient (flow_slice H.field t) (flow_slice H.pressure t)
      (H.grad t hti) (H.sol t hti) hx
  · intro t hti x hx
    rw [hH]
    exact (hm δ hδ h1 t hti x hx).trans (mul_le_mul_of_nonneg_right hm' hδ.le)
  · exact fun t ht x hx => (he δ hδ h1 t ht x hx).1
  · exact fun t ht x hx => (he δ hδ h1 t ht x hx).2.1
  · exact fun t ht m h Y hY hB hN x hx => (he δ hδ h1 t ht x hx).2.2 m h Y hY hB hN

end NavierStokes.Layers
