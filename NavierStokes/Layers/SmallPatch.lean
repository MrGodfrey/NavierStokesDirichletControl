module

public import NavierStokes.Layers.SmallOuter
import Mathlib.Tactic.Module

/-! # Superposition of a solenoidal layer and its harmonic outer correction -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} {I Z : Set ℝ} {L R W L' R' W' : Family d}
  {T : D.TubeWidth} {A : Flow d} {f : Profile}

structure Patch (T : D.TubeWidth) (I Z : Set ℝ) (L R W : Family d) : Prop where
  layer : T.Regular L
  outer : Outer D I R
  div : ∀ δ, 0 < δ → ∀ t, ∀ x ∈ D.carrier, Piola.div (L δ t) x = 0
  wall : ∀ δ t, t ∈ I → ∀ x ∈ frontier D.carrier, L δ t x + R δ t x = W δ t x
  zero : ∀ δ t, t ∈ Z → ∀ x ∈ closure D.carrier, L δ t x = 0 ∧ R δ t x = 0

namespace Patch

theorem empty : T.Patch I Z 0 0 0 :=
  ⟨⟨fun _ => contDiff_const,by simp⟩,Outer.zero,by simp [Piola.div],by simp,by simp⟩

theorem add (h : T.Patch I Z L R W) (k : T.Patch I Z L' R' W') :
    T.Patch I Z (L+L') (R+R') (W+W') := by
  refine ⟨h.layer.add k.layer,h.outer.add k.outer,?_,?_,?_⟩
  · intro δ hδ t x hx
    rw [Pi.add_apply,Pi.add_apply,Piola.div,fderiv_add
      ((h.layer.spatial _ _).differentiable (by simp) _)
      ((k.layer.spatial _ _).differentiable (by simp) _),map_add,← Piola.div,← Piola.div,
      h.div δ hδ _ _ hx,k.div δ hδ _ _ hx,add_zero]
  · intro δ t ht x hx
    simp only [Pi.add_apply,← h.wall δ t ht x hx,← k.wall δ t ht x hx]
    abel
  · intro δ t ht x hx
    obtain ⟨hl,hr⟩ := h.zero δ t ht x hx
    obtain ⟨hk,hj⟩ := k.zero δ t ht x hx
    simp [hl,hr,hk,hj]

theorem sum {ι : Type} [Fintype ι] {L R W : ι → Family d}
    (h : ∀ j, T.Patch I Z (L j) (R j) (W j)) :
    T.Patch I Z (∑ j, L j) (∑ j, R j) (∑ j, W j) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact empty
  | @insert i a hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem replace (h : T.Patch I Z L R W)
    (he : ∀ δ t, t ∈ I → ∀ x ∈ frontier D.carrier, W δ t x = W' δ t x) :
    T.Patch I Z L R W' :=
  { h with wall := fun δ t ht x hx => (h.wall δ t ht x hx).trans (he δ t ht x hx) }

end Patch

def projected (D : Domain d) (A : Flow d) (t : ℝ) (x : Point d) :=
  A t x - ⟪D.normalExtension x,A t x⟫ • D.normalExtension x

theorem projected_smooth (D : Domain d) (hA : ContDiff ℝ ∞ A.uncurry) :
    ContDiff ℝ ∞ (projected D A).uncurry := by
  have hn := D.normalExtension_smooth.comp (contDiff_snd (E := ℝ))
  exact hA.sub ((hn.inner ℝ hA).smul hn)

theorem projected_tangent (D : Domain d) (A : Flow d) (t : ℝ) (x : Point d)
    (hx : x ∈ frontier D.carrier) : ⟪D.normal x,projected D A t x⟫ = 0 := by
  rw [projected,D.normalExtension_eq hx,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,D.normal_unit hx,one_pow,mul_one,sub_self]

theorem weight_vanish {B : Point d → Point d} (hB : ContDiff ℝ ∞ B)
    (hz : EqOn B 0 (closure D.carrier)) :
    T.mainWeight B = 0 ∧ T.tailWeight B = 0 := by
  have hd (x) (hx : x ∈ frontier D.carrier) : D.surfaceDiv B x = 0 := by
    have he := fderivWithin_congr' hz (frontier_subset_closure hx) (𝕜 := ℝ)
    rw [fderivWithin_eq_fderiv (D.uniqueDiffOn_closure _ (frontier_subset_closure hx))
      (hB.differentiable (by simp) _)] at he
    simp at he
    simp [surfaceDiv,he]
  constructor <;> funext x <;> by_cases hx : x ∈ T.tube
  · simp [mainWeight,extend,indicator_of_mem hx,layer,sample,mainJet,hz (T.foot_closure hx)]
  · exact indicator_of_notMem hx _
  · simp [tailWeight,extend,indicator_of_mem hx,layer,sample,tailJet,hz (T.foot_closure hx),
      hd _ (T.foot_mem hx)]
  · exact indicator_of_notMem hx _

theorem moving_vanish (T : D.TubeWidth) (hA : ContDiff ℝ ∞ A.uncurry) {t : ℝ}
    (hz : EqOn (A t) 0 (closure D.carrier)) (f : Profile) (δ : ℝ) :
    T.moving A f δ t = 0 := by
  obtain ⟨h₁,h₂⟩ := weight_vanish (T := T) (flow_slice hA t) hz
  funext x
  simp [moving,packet,pulse,h₁,h₂]

end NavierStokes.Domain.TubeWidth
