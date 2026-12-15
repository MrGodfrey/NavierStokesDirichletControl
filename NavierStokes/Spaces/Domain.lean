module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Domains, normals, control sets and measures

The spatial points have the Euclidean norm. An open set with smooth
boundary is described locally by a regular defining function, with the
domain on its negative side. The given normal is determined by these
defining functions on the boundary. No smoothness of the edge of a control
patch, nor any condition about which components it meets, is required.
-/

@[expose] public section

open Set MeasureTheory TopologicalSpace
open scoped ContDiff

namespace NavierStokes

noncomputable section

/-- Coordinates in physical space. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Time is the first coordinate of space-time. -/
abbrev SpaceTime (d : ℕ) := ℝ × Point d

variable {d : ℕ}

/-- Unit spatial coordinate vector. -/
def axis (i : Fin d) : Point d := EuclideanSpace.single i 1

/-- Bounded connected domains with smooth one-sided boundary.
The normal has no prescribed value off the boundary. -/
structure Domain (d : ℕ) where
  carrier : Set (Point d)
  isOpen : IsOpen carrier
  connected : IsConnected carrier
  bounded : Bornology.IsBounded carrier
  normal : Point d → Point d
  charts : ∀ x ∈ frontier carrier, ∃ (U : Set (Point d)) (ρ : Point d → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧
    (∀ y ∈ U, y ∈ carrier ↔ ρ y < 0) ∧
    ∀ y ∈ U ∩ frontier carrier, ρ y = 0 ∧ gradient ρ y ≠ 0 ∧
      normal y = ‖gradient ρ y‖⁻¹ • gradient ρ y

namespace Domain

variable (D : Domain d)

/-- Open set used as the domain of test functions. -/
def region : Opens (Point d) := ⟨D.carrier, D.isOpen⟩

/-- The equation is tested only in the open space-time cylinder. -/
def cylinder (a b : ℝ) : Opens (SpaceTime d) :=
  ⟨Ioo a b ×ˢ D.carrier, isOpen_Ioo.prod D.isOpen⟩

@[simp] theorem coe_region : (D.region : Set (Point d)) = D.carrier := rfl

@[simp] theorem coe_cylinder (a b : ℝ) :
    (D.cylinder a b : Set (SpaceTime d)) = Ioo a b ×ˢ D.carrier := rfl

theorem compact_closure : IsCompact (closure D.carrier) := D.bounded.isCompact_closure

theorem compact_boundary : IsCompact (frontier D.carrier) :=
  D.compact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

theorem normal_unit {x : Point d} (hx : x ∈ frontier D.carrier) : ‖D.normal x‖ = 1 := by
  obtain ⟨U, ρ, _, hxU, _, _, h⟩ := D.charts x hx
  obtain ⟨_, hρ, hn⟩ := h x ⟨hxU, hx⟩
  rw [hn, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hρ)]

/-- A nonempty relatively open subset of the wall. -/
def IsPatch (Γ : Set (Point d)) : Prop :=
  Γ.Nonempty ∧ ∃ U : Set (Point d), IsOpen U ∧ Γ = frontier D.carrier ∩ U

/-- A nonempty open subset of the fluid region. -/
def IsInteriorControl (ω₀ : Set (Point d)) : Prop :=
  ω₀.Nonempty ∧ IsOpen ω₀ ∧ ω₀ ⊆ D.carrier

variable {D} {Γ Γ₀ ω₀ : Set (Point d)}

theorem IsPatch.subset (h : D.IsPatch Γ) : Γ ⊆ frontier D.carrier := by
  obtain ⟨_, _, _, rfl⟩ := h
  exact inter_subset_left

theorem IsPatch.measurableSet (h : D.IsPatch Γ) : MeasurableSet Γ := by
  obtain ⟨_, _, hU, rfl⟩ := h
  exact isClosed_frontier.measurableSet.inter hU.measurableSet

/-- Further restriction to an open set is again a patch if nonempty. -/
theorem IsPatch.inter_open (h : D.IsPatch Γ) (hU : IsOpen ω₀) (hne : (Γ ∩ ω₀).Nonempty) :
    D.IsPatch (Γ ∩ ω₀) := by
  obtain ⟨_, U, ho, rfl⟩ := h
  exact ⟨hne, U ∩ ω₀, ho.inter hU, inter_assoc _ _ _⟩

theorem IsInteriorControl.exists_ball (h : D.IsInteriorControl ω₀) :
    ∃ (x : Point d) (r : ℝ), 0 < r ∧ Metric.closedBall x r ⊆ ω₀ := by
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp h.2.1 x hx
  exact ⟨x, r/2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hb⟩

variable (D)

/-- The measure for all bulk L² spaces uses Lebesgue measure on D. -/
abbrev bulk : Measure (Point d) := volume.restrict D.carrier

end Domain

/-- Time measure; the actual endpoint values are specified separately. -/
abbrev timeMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Ioo a b)

end
end NavierStokes
