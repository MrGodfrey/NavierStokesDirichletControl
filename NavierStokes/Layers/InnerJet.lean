module

public import NavierStokes.Layers.InnerPole
import Mathlib.Tactic.Module

/-! # First two coefficients of products after scaling by the layer thickness -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {ε : ℝ} {D : Domain d} {T : D.TubeWidth}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Uniform (u : T.Stage ε E) := ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖u s‖ ≤ C

omit [NormedSpace ℝ E] in
theorem Uniform.add {u v : T.Stage ε E} (h : Uniform u) (k : Uniform v) :
    Uniform (fun s => u s + v s) := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := k
  exact ⟨_,add_nonneg ha hb,fun s => (norm_add_le _ _).trans (add_le_add (hu s) (hv s))⟩

theorem Uniform.delta {u : T.Stage ε E} (h : Uniform u) :
    Uniform (fun s => s.δ • u s) := by
  obtain ⟨a,ha,hu⟩ := h
  refine ⟨_,ha,fun s => ?_⟩
  rw [norm_smul,Real.norm_of_nonneg s.pos.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.small).trans (hu s)

theorem Decays.pair {u : T.Stage ε E} {v : T.Stage ε F} (h : Decays u) (k : Uniform v)
    (L : E →L[ℝ] F →L[ℝ] G) : Decays (fun s => L (u s) (v s)) := by
  obtain ⟨a,ha,hv⟩ := k
  apply h.factor (mul_nonneg (norm_nonneg L) ha)
  intro s
  apply ((L (u s)).le_opNorm _).trans
  rw [← mul_assoc,mul_comm ‖u s‖]
  exact mul_le_mul (L.le_opNorm _) (hv s) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

def Mild (A : Sheet d E) := Series (fun f => Flat f ∨ Cell f) univ A

theorem mild_outer {A : Sheet d E} (ha : OuterSeries A) : Mild A := by
  induction ha with
  | basic hs hi hf => exact .basic hs hi (.inl hf)
  | add h k ih ik => exact .add ih ik

theorem mild_inner {A : Sheet d E} (ha : Inner ε A) : Mild A := by
  induction ha with
  | basic hs _ hf => exact .basic hs (subset_univ _) (.inr hf)
  | add h k ih ik => exact .add ih ik

theorem Mild.uniform {A : Sheet d E} (ha : Mild A) : Uniform (T.evaluate ε A) := by
  induction ha with
  | @basic a f hs _ hf =>
    rcases hf with ⟨g,hg,rfl⟩ | hf
    · obtain ⟨C,hC,hc⟩ := hg.bounded
      obtain ⟨M,hm⟩ := (isCompact_Icc (a := 0) (b := ε) |>.prod T.core_compact
        ).exists_bound_of_continuousOn hs.continuous.continuousOn
      refine ⟨C * max 0 M,mul_nonneg hC (le_max_left ..),fun s => ?_⟩
      rw [evaluate,norm_smul]
      exact mul_le_mul (hc _) ((hm _ s.time_space).trans (le_max_right ..)) (norm_nonneg _) hC
    · exact ((Decays.profile hf).times (T := T) (A := a)
        isCompact_Icc hs.continuous.continuousOn).bounded
  | add h k ih ik => exact ih.add ik

structure Jet (P : Sheet d E → Prop) (R : T.Stage ε E → Prop)
    (u : T.Stage ε E) (a b : Sheet d E) : Prop where
  top : P a
  next : P b
  rest : ∃ r : T.Stage ε E, R r ∧ ∀ s, u s = a s.t s.x s.z s.angle +
    s.δ • b s.t s.x s.z s.angle + s.δ • s.δ • r s

abbrev BulkJet (u : T.Stage ε E) := Jet Mild Uniform u
abbrev InnerJet (u : T.Stage ε E) := Jet (Inner ε) Decays u

namespace Jet

variable {P : Sheet d E → Prop} {R : T.Stage ε E → Prop}
  {u u' : T.Stage ε E} {v : T.Stage ε F} {a a' b b' : Sheet d E} {c e : Sheet d F}

theorem cong (h : Jet P R u a b) (he : ∀ s, u s = u' s) : Jet P R u' a b :=
  (show u = u' by funext s; exact he s) ▸ h

theorem add_inner (h : InnerJet u a b) (k : InnerJet u' a' b') :
    InnerJet (u+u') (a+a') (b+b') := by
  obtain ⟨r,hr,hu⟩ := h.rest
  obtain ⟨s,hs,hv⟩ := k.rest
  refine ⟨h.top.add k.top,h.next.add k.next,_,hr.add hs,fun p => ?_⟩
  simp only [Pi.add_apply,hu,hv,smul_add]
  abel

theorem add_bulk (h : BulkJet u a b) (k : BulkJet u' a' b') :
    BulkJet (u+u') (a+a') (b+b') := by
  obtain ⟨r,hr,hu⟩ := h.rest
  obtain ⟨s,hs,hv⟩ := k.rest
  refine ⟨.add h.top k.top,.add h.next k.next,_,hr.add hs,fun p => ?_⟩
  simp only [Pi.add_apply,hu,hv,smul_add]
  abel

theorem bulk (h : InnerJet u a b) : BulkJet u a b := by
  obtain ⟨r,hr,hu⟩ := h.rest
  exact ⟨mild_inner h.top,mild_inner h.next,r,hr.bounded,hu⟩

theorem uniform (h : BulkJet u a b) : Uniform u := by
  obtain ⟨r,hr,hu⟩ := h.rest
  rw [funext hu]
  exact ((h.top.uniform (T := T) (ε := ε)).add (h.next.uniform.delta)).add hr.delta.delta

theorem weighted (h : InnerJet u a b) :
    InnerJet (fun s => s.z • u s) (fun t x z θ => z • a t x z θ)
      (fun t x z θ => z • b t x z θ) := by
  obtain ⟨r,hr,hu⟩ := h.rest
  refine ⟨h.top.weight,h.next.weight,_,hr.weight,fun s => ?_⟩
  rw [hu]
  module

theorem product (h : InnerJet u a b) (k : BulkJet v c e) (L : E →L[ℝ] F →L[ℝ] G) :
    InnerJet (fun s => L (u s) (v s))
      (fun t x z θ => L (a t x z θ) (c t x z θ))
      (fun t x z θ => L (a t x z θ) (e t x z θ) + L (b t x z θ) (c t x z θ)) := by
  have mul {f g : Profile} (hf : Cell f) (hg : Flat g ∨ Cell g) : Cell (f*g) :=
    hg.elim (Flat.times hf) hf.mul
  obtain ⟨r,hr,hu⟩ := h.rest
  obtain ⟨w,hw,hv⟩ := k.rest
  have ha : Decays (T.evaluate ε a) := h.top.decay
  have hb : Decays (T.evaluate ε b) := h.next.decay
  refine ⟨h.top.bilinear k.top mul L,.add (h.top.bilinear k.next mul L)
    (h.next.bilinear k.top mul L),_,((ha.pair hw L).add
      (hb.pair ((k.next.uniform (T := T) (ε := ε)).add hw.delta) L)).add
        (hr.pair k.uniform L),fun s => ?_⟩
  simp only [hu,hv,evaluate,map_add,add_apply,map_smul,smul_apply]
  module

theorem terms (h : InnerJet u a b) :
    Expansion (singular (singular u) - singular (singular (T.evaluate ε a))) b := by
  obtain ⟨r,hr,hu⟩ := h.rest
  refine ⟨h.next,hr.congr ?_⟩
  intro s
  simp only [singular,Pi.sub_apply,evaluate,hu,smul_add,inv_smul_smul₀ s.pos.ne']
  abel

theorem pole (h : InnerJet u a b) : Pole (singular (singular u)) a :=
  ⟨h.top,b,h.terms⟩

theorem fixed (T : D.TubeWidth) (ha : Inner ε a) (hb : Inner ε b) :
    InnerJet (fun s : T.Sample (Icc 0 ε) => a s.t s.x s.z s.angle +
      s.δ • b s.t s.x s.z s.angle) a b :=
  ⟨ha,hb,_,Decays.zero,by simp⟩

theorem bulk_fixed (T : D.TubeWidth) (ε : ℝ) (ha : Mild a) (hb : Mild b) :
    BulkJet (fun s : T.Sample (Icc 0 ε) => a s.t s.x s.z s.angle +
      s.δ • b s.t s.x s.z s.angle) a b :=
  ⟨ha,hb,fun _ => 0,⟨0,le_rfl,by simp⟩,by simp⟩

end Jet

end NavierStokes.Domain.TubeWidth
