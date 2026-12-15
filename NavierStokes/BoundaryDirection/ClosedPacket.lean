module

public import NavierStokes.BoundaryDirection.Blocks
import Mathlib.Tactic.Module

/-! # Wall identities and regularity of a packet with the zero-integral correction -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k : ℕ} {B : ℝ}
  {F : SpaceTime d → Point d} {x : Point d} {f : Profile}

namespace Linked

variable (X : Linked D J k B F)

def value (f : Profile) := angular (radialTail f 0) X.outer.U
def potential (f : Profile) := angular (radialTail f 0) X.outer.p

def closed (T : D.TubeWidth) (f : Profile) (δ : ℝ) :=
  packet T F f δ + δ • packet T (along D X.outer.U) (vent (radialTail f 0)) δ

theorem wall (T : D.TubeWidth) (hf : Cell f) (δ t : ℝ) (hx : x ∈ frontier D.carrier) :
    X.closed T f δ (t,x) + δ • X.value f (t/δ^2) (t,x) = f 0 (t/δ^2) • F (t,x) := by
  rw [closed,Pi.add_apply,Pi.smul_apply,add_right_comm]
  exact X.outer.closed T hf δ t hx

theorem regular (T : D.TubeWidth) (hf : Cell f) (δ : ℝ) :
    ContDiff ℝ ∞ (X.closed T f δ) ∧ Quiet D J (X.closed T f δ) := by
  have h := packet_active T X.main hf δ
  have g := packet_active T X.repair (hf.radialTail_spec.1.section_trig 0).vent_mem δ
  refine ⟨h.1.add (g.1.const_smul δ),?_⟩
  intro t ht x hx
  rw [closed,Pi.add_apply,Pi.smul_apply,h.2 t ht x hx,g.2 t ht x hx,smul_zero,add_zero]

theorem div (T : D.TubeWidth) (hf : Cell f) {δ : ℝ} (hδ : 0 < δ) (t : ℝ)
    (hx : x ∈ D.carrier) : Piola.div (sectionAt (X.closed T f δ) t) x = 0 := by
  let g := vent (radialTail f 0)
  have hg : Cell g := (hf.radialTail_spec.1.section_trig 0).vent_mem
  have h₁ := section_smooth (packet_active T X.main hf δ).1 t
  have h₂ := section_smooth (packet_active T X.repair hg δ).1 t
  change Piola.div (sectionAt (packet T F f δ) t +
    δ • sectionAt (packet T (along D X.outer.U) g δ) t) x = 0
  rw [NormalOuter.div_add (G := δ • sectionAt (packet T (along D X.outer.U) g δ) t) h₁ (h₂.const_smul δ),NormalOuter.div_smul h₂,
    packet_div T X.main hf hδ _ hx,packet_div T X.repair hg hδ _ hx,mul_zero,add_zero]

theorem harmonic (hf : Cell f) {C : ℝ} (hc : ∀ θ, ‖radialTail f 0 θ‖ ≤ C) :
    NormalOuter.Harmonic D J k (C*B) (X.value f) (X.potential f) :=
  X.outer.harmonic (hf.radialTail_spec.1.section_trig 0) hc

theorem anti (hf : Cell f) (ha : OddPhase f) : NormalOuter.Anti (X.value f) :=
  angular_odd (ha.tail hf) _

end Linked

namespace Tone

def primitive (a : Tone) := NormalOuter.primitive a.n a.u

theorem primitive_trig (a : Tone) : Trig a.primitive := by
  have he : a.primitive = Layers.wave a.n (-(a.u / (a.n * Complex.I))) := by
    funext θ; simp [primitive,NormalOuter.primitive,Layers.wave]
  rw [he]
  exact .basic _ _

theorem primitive_odd (a : Tone) (θ : ℝ) : a.primitive (θ + Real.pi) = -a.primitive θ := by
  unfold primitive NormalOuter.primitive
  rw [wave_odd a.odd]

end Tone
end NavierStokes.BoundaryDirection
