module

public import NavierStokes.Layers.InnerJet
import Mathlib.Tactic.Module

/-! # Splitting the two parts of a physical moving profile and its gradient -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

abbrev VectorSheet (d : ℕ) := Sheet d (Point d)

variable {d : ℕ} {ε : ℝ} {D : Domain d} {T : D.TubeWidth}
  {A B U V : VectorSheet d} {L : Family d}

def dx (A : VectorSheet d) : Sheet d (Piola.End d) :=
  fun t x z θ => fderiv ℝ (fun y => A t y z θ) x

def along (T : D.TubeWidth) (A : VectorSheet d) : Sheet d ℝ :=
  fun t x z θ => ⟪T.director x,A t x z θ⟫

structure Spatial (T : D.TubeWidth) (ε : ℝ) (L : Family d) (A B U V : VectorSheet d) :
    Prop extends T.Ordered (Icc 0 ε) L where
  main : Inner ε A
  tail : Inner ε B
  fast : Inner ε U
  extra : Inner ε V
  tangent : ∀ s : T.Sample (Icc 0 ε), T.evaluate ε (T.along A) s = 0
  field : ∀ s : T.Sample (Icc 0 ε), L s.δ s.t s.x = A s.t s.x s.z s.angle +
    s.δ • B s.t s.x s.z s.angle
  gradient : ∀ (s : T.Sample (Icc 0 ε)) v, fderiv ℝ (L s.δ s.t) s.x v =
    dx A s.t s.x s.z s.angle v + s.δ • dx B s.t s.x s.z s.angle v +
    (s.δ⁻¹ * ⟪T.inward s.x,v⟫) • (U s.t s.x s.z s.angle + s.δ • V s.t s.x s.z s.angle)

namespace Spatial

theorem add {A' B' U' V' : VectorSheet d} {L' : Family d}
    (h : T.Spatial ε L A B U V) (k : T.Spatial ε L' A' B' U' V') :
    T.Spatial ε (L+L') (A+A') (B+B') (U+U') (V+V') := by
  refine ⟨h.toOrdered.add k.toOrdered,h.main.add k.main,h.tail.add k.tail,h.fast.add k.fast,
    h.extra.add k.extra,?_,?_,?_⟩
  · intro s
    exact (inner_add_right (T.director s.x) (A s.t s.x s.z s.angle) (A' s.t s.x s.z s.angle)).trans
      ((congrArg₂ (·+·) (h.tangent s) (k.tangent s)).trans (add_zero _))
  · intro s
    simp only [Pi.add_apply,h.field,k.field,smul_add]
    abel
  · intro s v
    rw [Pi.add_apply,Pi.add_apply,fderiv_add
      ((h.spatial _ _).differentiable (by simp) s.x) ((k.spatial _ _).differentiable (by simp) s.x),
      add_apply,h.gradient,k.gradient]
    simp only [dx,Pi.add_apply]
    rw [fderiv_fun_add ((h.main.space _ _ _).differentiable (by simp) s.x)
        ((k.main.space _ _ _).differentiable (by simp) s.x),
      fderiv_fun_add ((h.tail.space _ _ _).differentiable (by simp) s.x)
        ((k.tail.space _ _ _).differentiable (by simp) s.x)]
    simp only [add_apply,smul_add]
    abel

theorem zero : T.Spatial ε 0 0 0 0 0 := by
  refine ⟨Ordered.zero,.zero Cell.zero,.zero Cell.zero,.zero Cell.zero,.zero Cell.zero,?_,?_,?_⟩
  · simp [evaluate,along]
  · simp
  · simp [dx]

theorem sum {ι : Type} [Fintype ι] {A B U V : ι → VectorSheet d} {L : ι → Family d}
    (h : ∀ i, T.Spatial ε (L i) (A i) (B i) (U i) (V i)) :
    T.Spatial ε (∑ i,L i) (∑ i,A i) (∑ i,B i) (∑ i,U i) (∑ i,V i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i a hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end Spatial

variable (T) {a : Flow d} {f : Profile}

def front (a : Flow d) (f : Profile) : VectorSheet d :=
  fun t x z θ => f z θ • T.mainWeight (a t) x

def back (a : Flow d) (f : Profile) : VectorSheet d :=
  fun t x z θ => f z θ • T.tailWeight (a t) x

theorem m_support : tsupport (fun t => T.mainWeight (a t)) ⊆ tsupport a := by
  apply closure_mono
  intro t h ht
  exact h (weight_vanish (T := T) (B := a t) (by rw [show a t = 0 from ht]; exact contDiff_const)
    (by rw [show a t = 0 from ht]; exact fun _ _ => rfl)).1

theorem b_support : tsupport (fun t => T.tailWeight (a t)) ⊆ tsupport a := by
  apply closure_mono
  intro t h ht
  exact h (weight_vanish (T := T) (B := a t) (by rw [show a t = 0 from ht]; exact contDiff_const)
    (by rw [show a t = 0 from ht]; exact fun _ _ => rfl)).2

theorem front_inner (ha : ContDiff ℝ ∞ a.uncurry) (hs : tsupport a ⊆ Ioo 0 ε) (hf : Cell f) :
    Inner ε (T.front a f) :=
  .basic (T.mainWeight_family ha) (T.m_support.trans hs) hf

theorem back_inner (ha : ContDiff ℝ ∞ a.uncurry) (hs : tsupport a ⊆ Ioo 0 ε) (hf : Cell f) :
    Inner ε (T.back a f) :=
  .basic (T.tailWeight_family ha) (T.b_support.trans hs) hf

theorem moving_spatial (ha : ContDiff ℝ ∞ a.uncurry) (hs : tsupport a ⊆ Ioo 0 ε)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,a t y⟫ = 0) (hf : Cell f) :
    T.Spatial ε (T.moving a f) (T.front a f) (T.back a (radialTail f))
      (T.front a (dz f)) (T.back a (dz (radialTail f))) := by
  have hg := hf.radialTail_spec.1
  refine ⟨T.moving_ordered isCompact_Icc ha ht hf,T.front_inner ha hs hf,
    T.back_inner ha hs hg,T.front_inner ha hs hf.dz_mem,T.back_inner ha hs hg.dz_mem,?_,
    fun _ => rfl,?_⟩
  · intro s
    rw [evaluate,along,(T.director_eq s.core).self_of_nhds,front,real_inner_smul_right,
      T.mainWeight_tangent (ht _) s.tube,mul_zero]
  · intro s v
    have hm : DifferentiableAt ℝ (T.mainWeight (a s.t)) s.x :=
      (flow_slice (A := fun t => T.mainWeight (a t)) (T.mainWeight_family ha) s.t).differentiable (by simp) _
    have hb : DifferentiableAt ℝ (T.tailWeight (a s.t)) s.x :=
      (flow_slice (A := fun t => T.tailWeight (a t)) (T.tailWeight_family ha) s.t).differentiable (by simp) _
    have hu := (T.pulse_smooth s.tube (flow_slice (A := fun t => T.mainWeight (a t)) (T.mainWeight_family ha) s.t).contDiffAt
      hf s.δ s.angle).differentiableAt (by simp)
    have hv := (T.pulse_smooth s.tube (flow_slice (A := fun t => T.tailWeight (a t)) (T.tailWeight_family ha) s.t).contDiffAt
      hg s.δ s.angle).differentiableAt (by simp)
    change fderiv ℝ (T.pulse s.δ (T.mainWeight (a s.t)) f s.angle +
      s.δ • T.pulse s.δ (T.tailWeight (a s.t)) (radialTail f) s.angle) s.x v = _
    rw [fderiv_add hu (hv.const_smul _),fderiv_const_smul hv,add_apply,
      smul_apply,T.pulse_deriv s.tube hm hf,T.pulse_deriv s.tube hb hg]
    simp only [dx,front,back,Sample.z,Sample.angle]
    rw [fderiv_fun_const_smul hm,fderiv_fun_const_smul hb,smul_apply,smul_apply]
    module

end NavierStokes.Domain.TubeWidth
