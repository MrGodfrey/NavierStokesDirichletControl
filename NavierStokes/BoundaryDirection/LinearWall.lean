module

public import NavierStokes.BoundaryDirection.ClosedPacket
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! # Linear layers and the tangential cancellation of their wall values -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B δ : ℝ} {U : SpaceTime d → Point d} {v : Driver D J K} {x : Point d}

namespace LinearBlock

variable (X : LinearBlock T k B U v) (a : Tone)

def leading (δ : ℝ) :=
  angular a.signal v.velocity.uncurry + δ • X.main.value a.first

def potential (δ : ℝ) :=
  angular a.signal v.p + δ • X.main.potential a.first

def harmonic :=
  X.geometry.value (resonant a.first) + X.boundary.value a.tail.first

def pressure :=
  X.geometry.potential (resonant a.first) + X.boundary.potential a.tail.first

def correction (δ : ℝ) :=
  angular a.primitive X.first.U + δ • angular a.tail.primitive X.second.U

def projection (δ : ℝ) :=
  angular a.signal X.first.p + δ • angular a.tail.signal X.second.p

def sublayer (δ : ℝ) :=
  X.geometry.closed T (resonant a.first) δ + X.boundary.closed T a.tail.first δ

def last (δ : ℝ) :=
  packet T X.first.U (vent a.primitive) δ +
    δ • packet T X.second.U (vent a.tail.primitive) δ

def layer (δ : ℝ) :=
  (Real.sqrt δ)⁻¹ • packet T v.layer.uncurry a.first δ +
    Real.sqrt δ • X.sublayer a δ + (δ*Real.sqrt δ) • X.last a δ

theorem last_wall (δ t : ℝ) (hx : x ∈ frontier D.carrier) :
    X.last a δ (t,x) + X.correction a δ (t/δ^2) (t,x) = 0 := by
  simp only [last,correction,Pi.add_apply,Pi.smul_apply,packet_vent T a.primitive_trig _ _ _ hx,
    packet_vent T a.tail.primitive_trig _ _ _ hx,angular]
  module

theorem sublayer_wall (δ t : ℝ) (hx : x ∈ frontier D.carrier) :
    X.sublayer a δ (t,x) + δ • X.harmonic a (t/δ^2) (t,x) =
      -(a.tail.signal (t/δ^2) • along D X.main.outer.U (t,x)) := by
  simp only [sublayer,harmonic,Pi.add_apply,smul_add]
  rw [add_add_add_comm,X.geometry.wall T a.first_mem.resonant_mem δ t hx,
    X.boundary.wall T a.tail.first_mem δ t hx,a.tail.first_wall]
  simp [resonant]

theorem leading_wall (δ t : ℝ) (hx : x ∈ frontier D.carrier) :
    packet T v.layer.uncurry a.first δ (t,x) + X.leading a δ (t/δ^2) (t,x) =
      a.signal (t/δ^2) • (v.F (t,x) • (-D.normal x)) +
        δ • (a.tail.signal (t/δ^2) • along D X.main.outer.U (t,x)) := by
  simp only [leading,Pi.add_apply,Pi.smul_apply,Linked.value]
  rw [add_comm (angular _ _ _ _),← add_assoc,X.main.outer.linked T a.first δ t hx,
    a.first_wall,a.tail_signal,← v.wall t hx]
  simp only [angular,Pi.smul_apply,Function.uncurry]
  module

private theorem merge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b c u v w r p q : E} (hδ : 0 < δ)
    (h : b+u = p + δ • q) (h' : c+δ • v = -q) (h'' : r+w = 0) :
    ((Real.sqrt δ)⁻¹ • b + Real.sqrt δ • c + (δ*Real.sqrt δ) • r) +
      (Real.sqrt δ)⁻¹ • u + (δ*Real.sqrt δ) • v + (δ*Real.sqrt δ) • w =
      (Real.sqrt δ)⁻¹ • p := by
  have he : (Real.sqrt δ)⁻¹ * δ = Real.sqrt δ := by
    exact (congrArg ((Real.sqrt δ)⁻¹ * ·) (Real.mul_self_sqrt hδ.le).symm).trans
      (inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hδ).ne' _)
  calc
    _ = (Real.sqrt δ)⁻¹ • (b+u) + Real.sqrt δ • (c+δ • v) +
        (δ*Real.sqrt δ) • (r+w) := by module
    _ = _ := by rw [h,h',h'',smul_add,smul_smul,he,smul_neg,smul_zero,add_zero,add_neg_cancel_right]

theorem wall (hδ : 0 < δ) (t : ℝ) (hx : x ∈ frontier D.carrier) :
    X.layer a δ (t,x) + (Real.sqrt δ)⁻¹ • X.leading a δ (t/δ^2) (t,x) +
        (δ*Real.sqrt δ) • X.harmonic a (t/δ^2) (t,x) +
        (δ*Real.sqrt δ) • X.correction a δ (t/δ^2) (t,x) =
      (Real.sqrt δ)⁻¹ • (a.signal (t/δ^2) • (v.F (t,x) • (-D.normal x))) := by
  simp only [layer,Pi.add_apply,Pi.smul_apply]
  exact merge hδ (X.leading_wall a δ t hx) (X.sublayer_wall a δ t hx)
    (X.last_wall a δ t hx)

end LinearBlock
end NavierStokes.BoundaryDirection
