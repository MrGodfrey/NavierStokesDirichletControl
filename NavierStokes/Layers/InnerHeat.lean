module

public import NavierStokes.Layers.InnerSource
import Mathlib.Tactic.Module

/-! # The two leading orders of the physical heat operator -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {ε : ℝ} {D : Domain d} (T : D.TubeWidth)
  {a : Flow d} {f : Profile}

def heatTerm (ε : ℝ) (L : Family d) : T.Stage ε (Point d) :=
  fun s => T.thermal (L s.δ) s.t s.x

theorem heatTerm_add {L K : Family d} (h : T.Regular L) (k : T.Regular K) :
    T.heatTerm ε (L+K) = T.heatTerm ε L + T.heatTerm ε K := by
  funext s
  exact T.thermal_sum (h.smooth _) (k.smooth _) _ s.inside

theorem heatTerm_sum {ι : Type} [Fintype ι] {L : ι → Family d}
    (h : ∀ i, T.Ordered (Icc 0 ε) (L i)) :
    T.heatTerm ε (∑ i,L i) = ∑ i,T.heatTerm ε (L i) := by
  classical
  suffices ∀ S : Finset ι, T.Ordered (Icc 0 ε) (∑ i ∈ S, L i) ∧
      T.heatTerm ε (∑ i ∈ S,L i) = ∑ i ∈ S,T.heatTerm ε (L i) from (this _).2
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨Ordered.zero,?_⟩
    funext s
    simp [heatTerm,thermal,D.vectorLaplace_eq _ s.inside]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(h i).add ih.1,?_⟩
    rw [T.heatTerm_add (h i).toRegular ih.1.toRegular,ih.2]

theorem ambientHeat_support : tsupport (ambientHeat a) ⊆ tsupport a := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro t ht
  by_contra h
  have he := notMem_tsupport_iff_eventuallyEq.mp h
  apply ht
  funext x
  have hd : (fun r => a r x) =ᶠ[𝓝 t] fun _ => 0 :=
    he.mono fun r hr => congrFun hr x
  simp [ambientHeat,hd.deriv_eq,show a t = 0 from he.self_of_nhds]

theorem curvature_support : tsupport (fun t => T.curvature (a t)) ⊆ tsupport a := by
  apply closure_mono
  intro t ht h
  apply ht
  funext x
  simp [curvature,show a t = 0 from h]

theorem bend_support : tsupport (T.bend a) ⊆ tsupport a :=
  (T.curvature_support (a := fun t => T.mainWeight (a t))).trans T.m_support

theorem moving_pole (ha : ContDiff ℝ ∞ a.uncurry) (hs : tsupport a ⊆ Ioo 0 ε)
    (hf : Cell f) : Pole (T.heatTerm ε (T.moving a f)) (T.front a (heat f)) := by
  have hu : Inner ε (fun t x z θ => dz f z θ • T.bend a t x) :=
    .basic (T.bend_smooth ha) (T.bend_support.trans hs) hf.dz_mem
  have hv := T.back_inner ha hs hf.radialTail_spec.1.heat_mem
  refine ⟨T.front_inner ha hs hf.heat_mem,_,hv.sub hu,?_⟩
  apply (T.moving_heat isCompact_Icc ha hf).congr
  intro s
  simp only [Pi.sub_apply,singular,evaluate,front,back,heatTerm]
  module

theorem moving_expansion (ha : ContDiff ℝ ∞ a.uncurry) (hs : tsupport a ⊆ Ioo 0 ε)
    (hf : Cell f) :
    Expansion (fun s : T.Sample (Icc 0 ε) => s.δ • T.heatTerm ε (T.moving a f) s)
      (T.front a (heat f)) := by
  refine ⟨T.front_inner ha hs hf.heat_mem,?_⟩
  apply (T.moving_first isCompact_Icc ha hf).congr
  intro s
  rw [heatTerm,front,mul_comm,mul_smul]

theorem peel_pole (ha : ContDiff ℝ ∞ a.uncurry) (hs : tsupport a ⊆ Ioo 0 ε)
    (hf : Cell f) (h₁ : ∀ z θ, heat f z θ = 0) (h₂ : ∀ z θ, heat (radialTail f) z θ = 0) :
    Pole (singular (T.heatTerm ε (T.moving a f)))
      (fun t x z θ => -(dz f z θ) • T.bend a t x) := by
  let u := fun t => T.mainWeight (a t)
  let v := fun t => T.tailWeight (a t)
  have hu : ContDiff ℝ ∞ u.uncurry := T.mainWeight_family ha
  have hv : ContDiff ℝ ∞ v.uncurry := T.tailWeight_family ha
  have uz (t) : ∀ x ∉ T.core, u t x = 0 := fun _ hx => T.extend_zero (T.mainJet_capped _) hx
  have vz (t) : ∀ x ∉ T.core, v t x = 0 := fun _ hx => T.extend_zero (T.tailJet_capped _) hx
  have ht := hf.radialTail_spec.1
  have hb : Inner ε (fun t x z θ => dz f z θ • T.bend a t x) :=
    .basic (T.bend_smooth ha) (T.bend_support.trans hs) hf.dz_mem
  have hc : Inner ε (fun t x z θ => dz (radialTail f) z θ • T.curvature (v t) x) :=
    .basic (T.curvature_smooth hv vz)
      (T.curvature_support.trans (T.b_support.trans hs)) ht.dz_mem
  have hd : Inner ε (fun t x z θ => f z θ • ambientHeat u t x) :=
    .basic (ambientHeat_smooth hu) (ambientHeat_support.trans (T.m_support.trans hs)) hf
  refine ⟨hb.neg.cong (by intros; rw [neg_smul];rfl),_,hd.sub hc,?_⟩
  apply (T.thermal_lower isCompact_Icc hv ht).congr
  intro s
  have hr := T.running_smooth hu uz hf s.δ
  have hw := T.running_smooth hv vz ht s.δ
  have he : T.moving a f s.δ = T.running s.δ u f + s.δ • T.running s.δ v (radialTail f) := rfl
  simp only [Pi.sub_apply,singular,evaluate,heatTerm,he]
  rw [T.thermal_sum (B := s.δ • T.running s.δ v (radialTail f)) hr
    ((contDiff_const (c := s.δ)).smul hw) _ s.inside,T.thermal_smul hw _ s.inside,
    smul_add,inv_smul_smul₀ s.pos.ne',T.running_heat s.tube s.inside hu hf,
    T.running_heat s.tube s.inside hv ht]
  have hu' : T.thermal u s.t s.x = ambientHeat u s.t s.x := by
    rw [thermal,D.vectorLaplace_eq _ s.inside]; rfl
  simp only [hu',h₁,h₂,zero_mul,zero_smul,Sample.z,Sample.angle,bend,u]
  module

end NavierStokes.Domain.TubeWidth

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {ε κ : ℝ}
  (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)

theorem lead_pole : Pole (singular (T.heatTerm ε (S.lead T))) (S.thetaHeat T) := by
  have h (i) := T.moving_spatial (S.amplitudeLift_smooth T i)
    (S.amplitudeLift_support T i) (S.amplitudeLift_tangent T i) (peel_mem (S.positive i) (-1))
  unfold lead thetaHeat
  rw [T.heatTerm_sum (fun i => (h i).toOrdered)]
  apply (Pole.sum fun i => T.peel_pole (S.amplitudeLift_smooth T i)
    (S.amplitudeLift_support T i) (peel_mem (S.positive i) (-1)) (peel_heat (S.positive i) _)
      (by rw [peel_tail (S.positive i)]; exact peel_heat (S.positive i) _)).cong
  intro s
  simp only [Finset.sum_apply,singular,Finset.smul_sum]

end NavierStokes.Domain.SlipFamily
