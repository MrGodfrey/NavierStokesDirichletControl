module

public import NavierStokes.Layers.InnerScale
import Mathlib.Tactic.Module

/-! # Outer normal velocity after division by depth -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {ε : ℝ} {D : Domain d} {T : D.TubeWidth}
  {a H K Z J : VectorSheet d} {w : Sheet d ℝ} {Y : Family d}

structure ScaledOuter (T : D.TubeWidth) (ε : ℝ) (Y : Family d) (a H : VectorSheet d)
    (w n p : Sheet d ℝ) : Prop where
  field : BulkJet (fun s : T.Sample (Icc 0 ε) => s.δ • Y s.δ s.t s.x) a H
  gradient : BulkJet (fun s : T.Sample (Icc 0 ε) =>
    s.δ • fderiv ℝ (Y s.δ s.t) s.x) (dx a) (dx H)
  normal : ∃ (W N : T.Stage ε ℝ), BulkJet W w 0 ∧ BulkJet N n p ∧ ∀ s,
    ⟪T.inward s.x,Y s.δ s.t s.x⟫ = s.z * W s + N s

theorem outer_along (T : D.TubeWidth) (ha : OuterSeries a) : OuterSeries (T.along a) := by
  exact (Series.director T).bilinear ha (fun ⟨u,hu,eu⟩ ⟨v,hv,ev⟩ =>
    ⟨_,hu.mul hv,by rw [eu,ev];rfl⟩) (innerSL ℝ)

def WallParallel (D : Domain d) (ε : ℝ) (A : VectorSheet d) :=
  ∀ t ∈ Icc 0 ε, ∀ y ∈ frontier D.carrier, ∀ z θ, ⟪D.normal y,A t y z θ⟫ = 0

structure OuterSlope (T : D.TubeWidth) (ε : ℝ) (a : VectorSheet d) (w : Sheet d ℝ) :
    Prop where
  series : OuterSeries w
  field : ∀ s : T.Sample (Icc 0 ε),
    ⟪T.inward s.x,a s.t s.x s.z s.angle⟫ = s.δ * s.z * w s.t s.x s.z s.angle
  wall : ∀ t x, x ∈ frontier D.carrier → ∀ z θ, w t x z θ =
    ⟪T.inward x, dx a t x z θ (T.inward x)⟫

theorem outerSlope_exists (T : D.TubeWidth) (ha : OuterSeries a) (ht : WallParallel D ε a) :
    ∃ w, T.OuterSlope ε a w := by
  obtain ⟨b,hb,he,hd⟩ := ha.divide T
  refine ⟨T.along b,T.outer_along hb,fun s => ?_,fun t x hx z θ => ?_⟩
  · have h := congrArg (inner ℝ (T.inward s.x)) (he s.t _ s.core s.z s.angle)
    rw [inner_sub_right,real_inner_smul_right,s.depth_eq] at h
    have hz : ⟪T.inward s.x,a s.t (T.foot s.x) s.z s.angle⟫ = 0 := by
      rw [T.inward_eq s.tube,inner_neg_left,ht _ s.time _ (T.foot_mem s.tube),neg_zero]
    rw [hz,sub_zero] at h
    rw [along,(T.director_eq s.core).self_of_nhds,h]
  · rw [along,(T.director_eq (T.core_wall hx)).self_of_nhds,hd t x hx]
    rfl

def OuterForm (Y : Family d) (a H K Z J : VectorSheet d) : Prop :=
  ∀ δ t z x, Y δ t x = δ⁻¹ • a t x z (t/δ^2) + H t x z (t/δ^2) +
    δ • (K t x z (t/δ^2) + Z t x z (t/δ^2)) + δ^2 • J t x z (t/δ^2)

theorem outer_form_derivative (h : OuterForm Y a H K Z J)
    (ha : OuterSeries a) (hh : OuterSeries H) (hk : OuterSeries K)
    (hz : OuterSeries Z) (hj : OuterSeries J) (δ t z : ℝ) (x : Point d) :
    fderiv ℝ (Y δ t) x = δ⁻¹ • dx a t x z (t/δ^2) + dx H t x z (t/δ^2) +
    δ • (dx K t x z (t/δ^2) + dx Z t x z (t/δ^2)) + δ^2 • dx J t x z (t/δ^2) := by
  have h₁ := (ha.space t z (t/δ^2)).differentiable (by simp) x
  have h₂ := (hh.space t z (t/δ^2)).differentiable (by simp) x
  have h₃ := (hk.space t z (t/δ^2)).differentiable (by simp) x
  have h₄ := (hz.space t z (t/δ^2)).differentiable (by simp) x
  have h₅ := (hj.space t z (t/δ^2)).differentiable (by simp) x
  rw [funext (h δ t z)]
  exact (((((h₁.hasFDerivAt.const_smul δ⁻¹).add h₂.hasFDerivAt).add
    ((h₃.hasFDerivAt.add h₄.hasFDerivAt).const_smul δ)).add
      (h₅.hasFDerivAt.const_smul (δ^2))).fderiv)

theorem outer_scaled {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a H K Z J : Sheet d E} {v : T.Stage ε E} (ha : OuterSeries a) (hh : OuterSeries H)
    (hk : OuterSeries K) (hz : OuterSeries Z) (hj : OuterSeries J)
    (he : ∀ s, v s = s.δ⁻¹ • a s.t s.x s.z s.angle + H s.t s.x s.z s.angle +
      s.δ • (K s.t s.x s.z s.angle + Z s.t s.x s.z s.angle) + s.δ^2 • J s.t s.x s.z s.angle) :
    BulkJet (fun s => s.δ • v s) a H := by
  refine ⟨mild_outer ha,mild_outer hh,_,((mild_outer (hk.add hz)).uniform (T := T) (ε := ε)).add
    (mild_outer hj).uniform.delta,fun s => ?_⟩
  rw [he,smul_add,smul_add,smul_add,smul_inv_smul₀ s.pos.ne']
  simp only [evaluate,Pi.add_apply]
  module

theorem scaled_outer (h : OuterForm Y a H K Z J)
    (ha : OuterSeries a) (hh : OuterSeries H) (hk : OuterSeries K)
    (hz : OuterSeries Z) (hj : OuterSeries J)
    (hw : T.OuterSlope ε a w) (ht : WallParallel D ε Z) :
    T.ScaledOuter ε Y a H w (T.along H) (T.along K) := by
  refine ⟨outer_scaled ha hh hk hz hj (fun s => h _ _ s.z _),
    outer_scaled ha.spaceD hh.spaceD hk.spaceD hz.spaceD hj.spaceD
      (fun s => outer_form_derivative h ha hh hk hz hj _ _ s.z _),?_⟩
  obtain ⟨b,hb⟩ := T.outerSlope_exists hz ht
  let W (s : T.Sample (Icc 0 ε)) := w s.t s.x s.z s.angle +
    s.δ * (s.δ * b s.t s.x s.z s.angle)
  let N (s : T.Sample (Icc 0 ε)) := T.evaluate ε (T.along H) s +
    s.δ * T.evaluate ε (T.along K) s + s.δ * (s.δ * T.evaluate ε (T.along J) s)
  refine ⟨W,N,⟨mild_outer hw.series,mild_outer (.zero Flat.one),_,
    (mild_outer hb.series).uniform,fun s => by simp [W,evaluate]⟩,
    ⟨mild_outer (T.outer_along hh),mild_outer (T.outer_along hk),_,
      (mild_outer (T.outer_along hj)).uniform,fun _ => rfl⟩,fun s => ?_⟩
  rw [h _ _ s.z]
  simp only [W,N,evaluate,along,(T.director_eq s.core).self_of_nhds,inner_add_right,
    real_inner_smul_right,← show s.angle = s.t / s.δ^2 from rfl,hw.field s,hb.field s]
  rw [← mul_assoc s.δ⁻¹,inv_mul_cancel_left₀ s.pos.ne']
  ring

end NavierStokes.Domain.TubeWidth
