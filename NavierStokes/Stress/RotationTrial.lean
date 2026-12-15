module

public import NavierStokes.Stress.RotationBulk
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Layers Osc

variable {p : Point 3} {T : D.TubeWidth} {a b t δ C κ ε : ℝ}
    {B : Data D (Ioo a b) Q} {U : Field 3}

variable {F : Split B U} (S : B.Layer T a b (mixCorrection F) δ C κ)
    (P : UnitTorque D Q p)

theorem trial_div (hu : Regular U) (ht : t ∈ Icc a b)
    {x : Point 3} (hx : x ∈ D.carrier) (hz : Piola.div (U t) x = 0) :
    Piola.div (trial S P ε t) x = 0 := by
  rw [trial,div_add (extFlow_regular S P ε hu) (regular_scale S.layer _),
    div_scale S.layer,S.divL t ht _ hx,extFlow,div_add (base_regular S ε hu)
      (extra_regular F P δ ε),base,extra,div_add hu (regular_scale (Z_regular S) _),
    div_add (regular_scale (fast_smooth _ _) _) (fast_smooth _ _),
    div_scale (Z_regular S),div_scale (fast_smooth _ _),Z_div S ht hx,
    mixCorrection_div F _ _ hx,B.correction_div,hz]
  simp

theorem trial_wall (hQ : Q ⊆ D.carrier) (ht : t ∈ Icc a b)
    {x : Point 3} (hx : x ∈ frontier D.carrier) (hz : U t x = 0) :
    trial S P ε t x = 0 := by
  have h : Z S t x + fast (mixCorrection F) δ t x + S.L t x = 0 := by
    rw [fast_eq]
    exact S.wall t ht x hx
  simp only [trial,extFlow,extra,base,Pi.add_apply,Pi.smul_apply,hz,zero_add,
    B.correction_wall P hQ δ t hx,add_zero,← smul_add,h,smul_zero]

def Inactive (F : Split B U) (t : ℝ) :=
  (∀ i, (B.W i).A t = 0) ∧ (∀ i, (F i).V t = 0)

theorem inactive_time (F : Split B U) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ t ∉ K, Inactive F t := by
  choose K hK hki hw using fun i => (B.W i).compact_time
  choose L hL hli hc using fun l => (F l).time
  refine ⟨(⋃ i, K i) ∪ (⋃ l, L l),(isCompact_iUnion hK).union (isCompact_iUnion hL),
    union_subset (iUnion_subset hki) (iUnion_subset hli),?_⟩
  intro t hz
  exact ⟨fun i => hw i t (fun h => hz (Or.inl (mem_iUnion.mpr ⟨i,h⟩))),
    fun l => hc l t (fun h => hz (Or.inr (mem_iUnion.mpr ⟨l,h⟩)))⟩

theorem Z_vanishes (ht : t ∈ Icc a b) (h : Inactive F t)
    {x : Point 3} (hx : x ∈ closure D.carrier) : Z S t x = 0 := by
  have hr := (S.vanishes t ht h.1 h.2 x hx).2
  simp [Z,spinSignal,Data.A,Osc.synthesis,h.1,hr]

theorem trial_vanishes (ht : t ∈ Icc a b) (h : Inactive F t)
    {x : Point 3} (hx : x ∈ closure D.carrier) : trial S P ε t x = U t x := by
  have hl := (S.vanishes t ht h.1 h.2 x hx).1
  simp [trial,extFlow,base,extra,Z_vanishes S ht h hx,B.correction_vanishes P h.1,
    fast_eq,FourierSum.eval,show ∀ i, (mixCorrection F).F i t = 0 from h.2,hl]

def layerError (ε t : ℝ) (x : Point 3) :=
  ε⁻¹ • Osc.heat D S.L t x + ε⁻¹ • fderiv ℝ (extFlow S P ε t) x (S.L t x) +
    (ε⁻¹)^2 • fderiv ℝ (S.L t) x (ε • extFlow S P ε t x + S.L t x)

theorem trial_identity (hε : ε^2 = δ) (hδ : 0 < δ)
    (hp : p ∈ tangentMotions D field) (h : B.Cancels p f)
    (hu : Regular U) {q : Scalar 3} (hq : ContDiff ℝ ∞ q.uncurry)
    (ht : t ∈ Ioo a b) {x : Point 3} (hx : x ∈ D.carrier)
    (he : D.pointNS U q t x = assemble f t x) :
    D.pointNS (trial S P ε) (potential S ε q) t x =
      assemble (torqueFree S P ε f) t x + (bulkError S P ε t x + layerError S P ε t x) := by
  have hn : ε ≠ 0 := by rintro rfl; simp [← hε] at hδ
  have ho := extFlow_regular S P ε hu
  rw [← add_assoc,← bulk_identity S P hε hδ hp h hu hq ht hx he,pointNS_eq,pointNS_eq,
    trial,heat_add_field ho (regular_scale S.layer _) t hx,heat_scale S.layer _ t hx,
    transport_add ho (regular_scale S.layer _),mixed_scale S.layer,transport_scale S.layer,
    layerError,map_add,map_smul,smul_add,Osc.mixed,Osc.transport,Osc.transport,smul_add,
    ← mul_smul,show ε⁻¹ ^ 2 * ε = ε⁻¹ by rw [sq,mul_assoc,inv_mul_cancel₀ hn,mul_one]]
  abel

end
end NavierStokes.Stress.Rotation
