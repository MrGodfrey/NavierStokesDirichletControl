module

public import NavierStokes.Pressure.LocalDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring slice mass on a connected domain

A cell is a ball with room for triple dilation and a smooth unit density.
Transfer is represented by a continuous linear operator on tests, not
merely by a pointwise existential solution of the divergence equation.
Connectedness propagates the construction through overlapping cells.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set Metric MeasureTheory TopologicalSpace
open scoped Distributions

variable {d : ℕ} {D : Domain d}

/-- A spatial ball and a choice of spatial mass profile. -/
structure Cell (D : Domain d) where
  center : Point d
  radius : ℝ
  pos : 0 < radius
  room : ball center (3 * radius) ⊆ D.carrier
  ρ : 𝓓(openBall center radius, ℝ)
  unit : (∫ y, ρ y) = 1

def Cell.region (B : Cell D) : Set (Point d) := ball B.center B.radius

theorem Cell.isOpen (B : Cell D) : IsOpen B.region := isOpen_ball

theorem Cell.center_mem (B : Cell D) : B.center ∈ B.region := mem_ball_self B.pos

theorem Cell.subset (B : Cell D) : B.region ⊆ D.carrier :=
  (ball_subset_ball (by linarith [B.pos] : B.radius ≤ 3 * B.radius)).trans B.room

theorem cell_at {x : Point d} (hx : x ∈ D.carrier) : ∃ B : Cell D, x ∈ B.region := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp D.isOpen x hx
  have hr' : 0 < r / 3 := by linarith
  obtain ⟨ρ,hρ⟩ := exists_density x hr'
  have hroom : ball x (3 * (r / 3)) ⊆ D.carrier := by
    rwa [show 3 * (r / 3) = r by ring]
  let B : Cell D := ⟨x,r / 3,hr',hroom,ρ,hρ⟩
  exact ⟨B,B.center_mem⟩

theorem cell_nonempty (D : Domain d) : Nonempty (Cell D) := by
  obtain ⟨x,hx⟩ := D.connected.nonempty
  obtain ⟨B,_⟩ := cell_at hx
  exact ⟨B⟩

variable (D) (a b : ℝ)

/-- The divergence of the operator transfers the slice mass from ρ to σ. -/
def Transfers (ρ σ : Point d → ℝ) : Prop :=
  ∃ L : Fin d → D.Test a b →L[ℝ] D.Test a b,
    ∀ (φ : D.Test a b) (z : SpaceTime d),
      (∑ i, Domain.dx i (L i φ) z) = (ρ z.2 - σ z.2) * sliceMass φ z.1

theorem Transfers.refl (ρ : Point d → ℝ) : Transfers D a b ρ ρ := by
  refine ⟨fun _ => 0, fun φ z => ?_⟩
  simp [Domain.dx]

variable {D a b}

theorem Transfers.trans {ρ σ ξ : Point d → ℝ} (h : Transfers D a b ρ σ)
    (h' : Transfers D a b σ ξ) : Transfers D a b ρ ξ := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := h'
  refine ⟨fun i => L i + M i, fun φ z => ?_⟩
  have e (i : Fin d) : Domain.dx i ((L i + M i) φ) z =
      Domain.dx i (L i φ) z + Domain.dx i (M i φ) z := by
    simp [Domain.dx]
  simp only [e, Finset.sum_add_distrib, hL φ z, hM φ z]
  ring

theorem transfers_ball {c : Point d} {r : ℝ} (hr : 0 < r)
    (h : ball c (3*r) ⊆ D.carrier)
    (ρ σ : 𝓓(openBall c r, ℝ)) (hρ : (∫ y, ρ y) = 1) (hσ : (∫ y, σ y) = 1) :
    Transfers D a b ρ σ :=
  ⟨transferDomain hr h ρ σ, transferDomain_div hr h ρ σ hρ hσ⟩

theorem transfers_overlap {B C : Cell D} (h : (B.region ∩ C.region).Nonempty) :
    Transfers D a b B.ρ C.ρ := by
  obtain ⟨ρ,σ,hρσ,hρ,hσ⟩ := shared_density h
  have hl : Transfers D a b B.ρ ρ := transfers_ball B.pos B.room B.ρ ρ B.unit hρ
  rw [hρσ] at hl
  exact hl.trans (transfers_ball C.pos C.room σ C.ρ hσ C.unit)

theorem transfers_connected (B A : Cell D) : Transfers D a b B.ρ A.ρ := by
  let P := {C : Cell D | Transfers D a b C.ρ A.ρ}
  let U := ⋃ C ∈ P, C.region
  let V := ⋃ C ∈ Pᶜ, C.region
  have ho : IsOpen U := isOpen_biUnion fun C _ => C.isOpen
  have ho' : IsOpen V := isOpen_biUnion fun C _ => C.isOpen
  have hf : D.carrier ⊆ U ∪ V := by
    intro x hx
    obtain ⟨C,hC⟩ := cell_at hx
    by_cases hp : C ∈ P
    · exact Or.inl (mem_iUnion₂.mpr ⟨C,hp,hC⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨C,hp,hC⟩)
  have ha : A ∈ P := Transfers.refl D a b _
  by_contra hn
  have hb : B ∈ Pᶜ := hn
  obtain ⟨x,_,hu,hv⟩ := D.connected.isPreconnected U V ho ho' hf
    ⟨A.center,A.subset A.center_mem,mem_iUnion₂.mpr ⟨A,ha,A.center_mem⟩⟩
    ⟨B.center,B.subset B.center_mem,mem_iUnion₂.mpr ⟨B,hb,B.center_mem⟩⟩
  obtain ⟨C,hC,hxC⟩ := mem_iUnion₂.mp hu
  obtain ⟨E,hE,hxE⟩ := mem_iUnion₂.mp hv
  have he : Transfers D a b E.ρ C.ρ := transfers_overlap ⟨x,hxE,hxC⟩
  exact hE (he.trans hC)

/-- A test supported on one cell can be solved relative to an arbitrarily
distant, but fixed, reference density. -/
theorem solve_to_anchor (B A : Cell D) {K : Compacts (SpaceTime d)}
    (hK : (K : Set (SpaceTime d)) ⊆ cylinder (interval a b) B.center B.radius) :
    ∃ L : Fin d → 𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] D.Test a b,
      ∀ (φ : 𝓓_{K}(SpaceTime d, ℝ)) (z : SpaceTime d),
        (∑ i, Domain.dx i (L i φ) z) = φ z - A.ρ z.2 * sliceMass φ z.1 := by
  obtain ⟨M,hM⟩ := transfers_connected (a := a) (b := b) B A
  have hD : (K : Set (SpaceTime d)) ⊆ D.cylinder a b := hK.trans (in_domain B.subset)
  let J := TestFunction.ofSupportedInCLM (F := ℝ) (n := ⊤) ℝ hD
  let L := solveDomain B.pos B.room hK B.ρ
  refine ⟨fun i => L i + (M i ∘L J), fun φ z => ?_⟩
  have e (i : Fin d) : Domain.dx i ((L i + (M i ∘L J)) φ) z =
      Domain.dx i (L i φ) z + Domain.dx i (M i (J φ)) z := by
    simp [Domain.dx]
  have hL := solveDomain_div B.pos B.room hK B.ρ B.unit φ z
  simp only [e, Finset.sum_add_distrib, hM (J φ) z]
  unfold L
  rw [hL, show ⇑(J φ) = ⇑φ by rfl]
  ring

end
end NavierStokes.Pressure
