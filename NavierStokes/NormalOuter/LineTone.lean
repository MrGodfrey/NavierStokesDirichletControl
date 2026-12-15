module

public import NavierStokes.NormalOuter.LineMerge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One tone with its wall, curvature and projection repairs -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


variable {K : Set (Point d)} {v : Driver D J K} {C : ℝ}

structure Seven (p : ℝ × ℝ) (a : Tone) : Prop where
  main : Measured p a.first
  geo : Measured p (resonant a.first)
  repair : Measured p (vent (radialTail (resonant a.first) 0))
  boundary : Measured p a.tail.first
  other : Measured p (vent (radialTail a.tail.first 0))
  first : Measured p (vent a.primitive)
  last : Measured p (vent a.tail.primitive)

theorem seven (a : Tone) : ∀ᶠ p in rates, Seven p a := by
  have hm := a.first_mem
  have hg := hm.resonant_mem
  have hb := a.tail.first_mem
  have h (g : Profile) (hc : Cell g) (ho : OddPhase g) :=
    measured (hc.radialTail_spec.1.section_trig 0).vent_mem (vent_odd (ho.tail hc))
  filter_upwards [measured hm a.first_odd,measured hg a.first_odd.resonance,
    h _ hg a.first_odd.resonance,measured hb a.tail.first_odd,h _ hb a.tail.first_odd,
    measured a.primitive_trig.vent_mem (vent_odd a.primitive_odd),
    measured a.tail.primitive_trig.vent_mem (vent_odd a.tail.primitive_odd)]
    with p h₀ h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩

def toneLoad (X : LinearBlock T k B U v) (a : Tone) (δ : ℝ) : Family d :=
  merge δ
    (orders T δ a.first U v.layer.uncurry)
    (orders T δ (resonant a.first) U (BoundaryDirection.curvature T U v.layer.uncurry))
    (orders T δ (vent (radialTail (resonant a.first) 0)) U (along D X.geometry.outer.U))
    (orders T δ a.tail.first U (fun z => -along D X.main.outer.U z))
    (orders T δ (vent (radialTail a.tail.first 0)) U (along D X.boundary.outer.U))
    (orders T δ (vent a.primitive) U X.first.U)
    (orders T δ (vent a.tail.primitive) U X.second.U)

theorem one_tone (X : LinearBlock T k B U v) (a : Tone) (hu : ContDiff ℝ ∞ U)
    (hf : ∀ {F}, Active D J k F B → Frame T J l C U F)
    (hm : Seven p a) (hc : 0 ≤ C) (hp : 0 ≤ p.1) (hd : δ ∈ Ioc 0 1) :
    Realizes T U δ (X.layer a δ) (toneLoad X a δ) ∧
    Sheet T J l δ p (39*C*(Real.sqrt δ)⁻¹) (toneLoad X a δ) := by
  have h₀ := hf X.main.main.toActive
  have h₁ := hf X.geometry.main.toActive
  have h₂ := hf X.geometry.repair.toActive
  have h₃ := hf X.boundary.main.toActive
  have h₄ := hf X.boundary.repair.toActive
  have h₅ := hf (LinearBlock.tangent X.first).toActive
  have h₆ := hf (LinearBlock.tangent X.second).toActive
  constructor
  · exact merge_realizes
      (h₀.realizes hu X.main.main hm.main.cell hd)
      (h₁.realizes hu X.geometry.main hm.geo.cell hd)
      (h₂.realizes hu X.geometry.repair hm.repair.cell hd)
      (h₃.realizes hu X.boundary.main hm.boundary.cell hd)
      (h₄.realizes hu X.boundary.repair hm.other.cell hd)
      (h₅.realizes hu (LinearBlock.tangent X.first) hm.first.cell hd)
      (h₆.realizes hu (LinearBlock.tangent X.second) hm.last.cell hd)
  · exact merge_sheet hd hp hc
      (h₀.pair h₁ hc hp hm.main hm.geo a.first_heat a.tail_heat hd)
      (h₂.second hc hp hm.repair hd)
      (h₃.heat_zero hc hp hm.boundary a.tail.first_heat hd)
      (h₄.second hc hp hm.other hd)
      (h₅.second hc hp hm.first hd)
      (h₆.second hc hp hm.last hd)

end NavierStokes.BoundaryDirection.NormalLine
