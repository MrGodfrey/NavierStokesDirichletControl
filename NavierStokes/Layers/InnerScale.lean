module

public import NavierStokes.Layers.InnerSpatial
import Mathlib.Tactic.Module

/-! # The rescaled inner field and the unscaled normal component -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {ε : ℝ} {D : Domain d} {T : D.TubeWidth}
  {A B U V C H W X : VectorSheet d} {L K M : Family d}

structure ScaledInner (T : D.TubeWidth) (ε : ℝ) (L : Family d) (A B U V : VectorSheet d)
    (N P : Sheet d ℝ) : Prop where
  field : InnerJet (fun s : T.Sample (Icc 0 ε) => s.δ • L s.δ s.t s.x) A B
  normal : InnerJet (fun s : T.Sample (Icc 0 ε) => ⟪T.inward s.x,L s.δ s.t s.x⟫) N P
  gradient : ∃ (R : T.Stage ε (Piola.End d)) (S : T.Stage ε (Point d)),
    InnerJet R (dx A) (dx B) ∧ InnerJet S U V ∧ ∀ s v,
      s.δ • fderiv ℝ (L s.δ s.t) s.x v = R s v + (s.δ⁻¹ * ⟪T.inward s.x,v⟫) • S s

def superpose (L K M : Family d) : Family d :=
  fun δ => δ⁻¹ • L δ + (K δ + δ • M δ)

theorem spatial_field (h : T.Spatial ε L A B U V) (k : T.Spatial ε K C H W X)
    (m : T.Ordered (Icc 0 ε) M) :
    InnerJet (fun s : T.Sample (Icc 0 ε) => s.δ • superpose L K M s.δ s.t s.x) A (B+C) := by
  refine ⟨h.main,h.tail.add k.main,_,(k.tail.decay (T := T)).add m.value,fun s => ?_⟩
  simp only [superpose,Pi.add_apply,Pi.smul_apply,h.field,k.field,smul_add,
    smul_inv_smul₀ s.pos.ne']
  abel

theorem spatial_normal (h : T.Spatial ε L A B U V) (k : T.Spatial ε K C H W X)
    (m : T.Ordered (Icc 0 ε) M) :
    InnerJet (fun s : T.Sample (Icc 0 ε) => ⟪T.inward s.x,superpose L K M s.δ s.t s.x⟫)
      (T.along B) (T.along H) := by
  refine ⟨h.tail.normal T,k.tail.normal T,_,m.normal,fun s => ?_⟩
  have ha := h.tangent s
  have hc := k.tangent s
  simp only [evaluate,along,(T.director_eq s.core).self_of_nhds] at ha hc
  simp only [superpose,Pi.add_apply,Pi.smul_apply,h.field,k.field,inner_add_right,real_inner_smul_right,
    along,(T.director_eq s.core).self_of_nhds,ha,hc,zero_add,smul_eq_mul,inv_mul_cancel_left₀ s.pos.ne',
    mul_inv_cancel_left₀ s.pos.ne',add_assoc]

theorem spatial_gradient (h : T.Spatial ε L A B U V) (k : T.Spatial ε K C H W X)
    (m : T.Ordered (Icc 0 ε) M) :
    ∃ (R : T.Stage ε (Piola.End d)) (S : T.Stage ε (Point d)),
    InnerJet R (dx A) (dx (B+C)) ∧ InnerJet S U (V+W) ∧ ∀ s v,
      s.δ • fderiv ℝ (superpose L K M s.δ s.t) s.x v =
        R s v + (s.δ⁻¹ * ⟪T.inward s.x,v⟫) • S s := by
  obtain ⟨p,q,hp,hq,he⟩ := m.deriv
  let R (s : T.Sample (Icc 0 ε)) := dx A s.t s.x s.z s.angle +
    s.δ • dx (B+C) s.t s.x s.z s.angle +
    s.δ • s.δ • (dx H s.t s.x s.z s.angle + p s)
  let S (s : T.Sample (Icc 0 ε)) := U s.t s.x s.z s.angle +
    s.δ • (V+W) s.t s.x s.z s.angle +
    s.δ • s.δ • (X s.t s.x s.z s.angle + q s)
  refine ⟨R,S,⟨h.main.spaceD,(h.tail.add k.main).spaceD,_,(k.tail.spaceD.decay (T := T)).add hp,
    fun _ => rfl⟩,⟨h.fast,h.extra.add k.fast,_,(k.extra.decay (T := T)).add hq,
    fun _ => rfl⟩,fun s v => ?_⟩
  have hl := (h.spatial s.δ s.t).differentiable (by simp) s.x
  have hk := (k.spatial s.δ s.t).differentiable (by simp) s.x
  have hm := (m.spatial s.δ s.t).differentiable (by simp) s.x
  have hd : dx (B+C) s.t s.x s.z s.angle =
      dx B s.t s.x s.z s.angle + dx C s.t s.x s.z s.angle :=
    fderiv_add ((h.tail.space _ _ _).differentiable (by simp) s.x)
      ((k.main.space _ _ _).differentiable (by simp) s.x)
  rw [superpose,Pi.add_apply,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,
    fderiv_add (hl.const_smul _) (hk.add (hm.const_smul _)),fderiv_const_smul hl,
    fderiv_add hk (hm.const_smul _),fderiv_const_smul hm]
  simp only [add_apply,smul_apply,smul_add,smul_inv_smul₀ s.pos.ne',h.gradient,k.gradient,
    he,R,S,hd,Pi.add_apply]
  module

theorem Spatial.scaled (h : T.Spatial ε L A B U V) (k : T.Spatial ε K C H W X)
    (m : T.Ordered (Icc 0 ε) M) :
    T.ScaledInner ε (superpose L K M) A (B+C) U (V+W) (T.along B) (T.along H) :=
  ⟨spatial_field h k m,spatial_normal h k m,spatial_gradient h k m⟩

end NavierStokes.Domain.TubeWidth
