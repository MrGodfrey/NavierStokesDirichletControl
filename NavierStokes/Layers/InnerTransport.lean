module

public import NavierStokes.Layers.InnerSource
import Mathlib.Tactic.Module

/-! # Exact transport expansion, including the normal velocity -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {ε : ℝ} {D : Domain d} {T : D.TubeWidth}
  {a H A B U V : VectorSheet d} {w n p N P : Sheet d ℝ} {Y L : Family d}

def transportTerm (T : D.TubeWidth) (ε : ℝ) (Y L : Family d) : T.Stage ε (Point d) :=
  fun s => fderiv ℝ (Y s.δ s.t) s.x (L s.δ s.t s.x) +
    fderiv ℝ (L s.δ s.t) s.x (Y s.δ s.t s.x + L s.δ s.t s.x)

def transportNext (a H A B U V : VectorSheet d) (w n p N P : Sheet d ℝ) : VectorSheet d :=
  fun t x z θ => (dx H t x z θ (A t x z θ) + dx a t x z θ (B t x z θ)) +
    (dx A t x z θ (H t x z θ + B t x z θ) + dx B t x z θ (a t x z θ + A t x z θ)) +
    ((0:ℝ) • (z • U t x z θ) + w t x z θ • (z • V t x z θ)) +
    ((p t x z θ + P t x z θ) • U t x z θ + (n t x z θ + N t x z θ) • V t x z θ)

theorem transport_identity {y l R : Piola.End d} {x u v m : Point d} {δ z W k : ℝ}
    (hd : 0 < δ) (hg : ∀ r, δ • l r = R r + (δ⁻¹ * ⟪m,r⟫) • v)
    (hn : ⟪m,x⟫ = z * W + k) :
    (δ • y) (δ • u) + R (δ • x + δ • u) + W • (z • v) + (k + ⟪m,u⟫) • v =
      δ • δ • (y u + l (x+u)) := by
  rw [smul_add,smul_add,hg,inner_add_right,hn,smul_add,smul_smul δ (δ⁻¹ * _),
    ← mul_assoc, mul_inv_cancel₀ hd.ne',one_mul,smul_apply,map_smul,
    ← smul_add δ x u,map_smul]
  module

theorem transport_jet (h : T.ScaledInner ε L A B U V N P)
    (k : T.ScaledOuter ε Y a H w n p) :
    InnerJet (fun s : T.Sample (Icc 0 ε) => s.δ • s.δ • T.transportTerm ε Y L s)
      (advective a A U w n N) (transportNext a H A B U V w n p N P) := by
  obtain ⟨R,S,hr,hs,hg⟩ := h.gradient
  obtain ⟨W,K,hw,hk,hn⟩ := k.normal
  let ev := ContinuousLinearMap.apply ℝ (E' := Point d) (Point d)
  let sm := ContinuousLinearMap.lsmul ℝ (E := Point d) ℝ
  have h₁ := h.field.product k.gradient ev
  have h₂ := hr.product (k.field.add_bulk h.field.bulk) ev.flip
  have h₃ := hs.weighted.product hw sm.flip
  have h₄ := hs.product (hk.add_bulk h.normal.bulk) sm.flip
  refine (((h₁.add_inner h₂).add_inner h₃).add_inner h₄).cong ?_
  intro s
  exact transport_identity s.pos (hg s) (hn s)

theorem transport_pole (h : T.ScaledInner ε L A B U V N P)
    (k : T.ScaledOuter ε Y a H w n p) :
    Pole (T.transportTerm ε Y L) (advective a A U w n N) := by
  apply (transport_jet h k).pole.cong
  intro s
  simp only [singular,inv_smul_smul₀ s.pos.ne']

theorem transport_change {L' Y' : Family d}
    (h : T.ScaledInner ε L A B U V N P) (k : T.ScaledOuter ε Y a H w n p)
    (h' : T.ScaledInner ε L' A B U V N P) (k' : T.ScaledOuter ε Y' a H w n p) :
    Decays (T.transportTerm ε Y' L' - T.transportTerm ε Y L) := by
  apply ((transport_jet h' k').terms.lower.sub (transport_jet h k).terms.lower).congr
  intro s
  simp only [singular,inv_smul_smul₀ s.pos.ne',Pi.sub_apply]
  abel

end NavierStokes.Domain.TubeWidth
