module

public import NavierStokes.BoundaryEntry.Transfer
public import NavierStokes.Remainder.RapidWall
import Mathlib.Tactic.Linarith

/-! # Endpoint conversion for the normal direction

The choice of the slow motion may depend on the requested accuracy.
Afterwards its constants and free tail are held fixed when the thickness
of the layer tends to zero.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Remainder Linear Linear.Boundary.Entry Strong

variable {d : ℕ} {D : Domain d} {Γ Γ₀ Γ₁ : Set (Point d)}

structure Approximation (D : Domain d) (Γ₀ : Set (Point d)) (a b s δ M κ : ℝ)
    (Y : Pair d) (y : D.VGraph) where
  U : ℝ → Point d → Point d
  p : ℝ → Point d → ℝ
  L : NavierStokes.Force d
  g : SpaceTime d → ℝ
  continuous : Continuous L
  smooth : ContDiff ℝ ∞ U.uncurry
  pressure : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (p t)
  div : ∀ t ∈ Icc a b, ∀ z ∈ D.carrier, Piola.div (U t) z = 0
  equation : ∀ t ∈ Icc a b, ∀ z ∈ D.carrier, D.pointNS U p t z = L (t,z)
  bounds : Rapid D U continuous a b δ M κ
  tail : ∀ t ∈ Ioo s b, ∀ z ∈ D.carrier, L (t,z) = 0 ∧ ‖U t z‖ ≤ M ∧
    D.wallDist z * ‖fderiv ℝ (U t) z‖ ≤ M
  scalar : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  support : D.wallSupport g ⊆ Ioo a b ×ˢ Γ₀
  wall : ∀ t ∈ Icc a b, ∀ z ∈ frontier D.carrier, U t z = g (t,z) • D.normal z
  start : Y.U a =ᵐ[D.bulk] U a
  finish : ⇑(D.VEmbed y) =ᵐ[D.bulk] fun z => U b z - Y.U b z

def BuildsNormal (D : Domain d) (Γ₀ Γ₁ : Set (Point d)) : Prop :=
  ∀ {a b : ℝ} {Y : Pair d}, SmoothArc D Γ₁ a b Y → b-a ≤ 1 →
    ∀ η : ℝ, 0 < η → ∀ κ : ℝ, 0 < κ →
    ∃ s ∈ Ico a b, ∃ M : ℝ, 0 ≤ M ∧ ∃ y : D.VGraph, ‖y‖ < η ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ δ ∈ Ioc (0:ℝ) ρ,
      Nonempty (Approximation D Γ₀ a b s δ M κ Y y)

theorem BuildsNormal.transfer (h : BuildsNormal D Γ₀ Γ₁)
    (hd : d = 2 ∨ d = 3) (hΓ : Γ₀ ⊆ Γ) : Transfer D Γ Γ₀ Γ₁ := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> decide⟩
  obtain ⟨N,hn,hc,_⟩ := (stokesH2 D).physical_exists hd
  obtain ⟨κ,hκ,H⟩ := rapid_wall hn hc
  intro a b Y x hY ht hx η hη
  obtain ⟨s,hs,M,hM,y,hy,hA⟩ := h hY ht _ (half_pos hη) κ hκ
  obtain ⟨ρ,hρ,hsol⟩ := H hs.1 hs.2 M hM _ (half_pos hη)
  obtain ⟨δ,hδ,⟨A⟩⟩ := hA ρ hρ
  obtain ⟨c,u,hc',hu,z,hz,he⟩ := hsol A.continuous hδ.1 hδ.2 A.smooth A.pressure
    A.div A.equation A.bounds A.tail A.scalar A.compact A.support hΓ A.wall (hx.trans A.start)
  refine ⟨c,u,hc',hu,z+y,(norm_add_le _ _).trans_lt (by linarith),?_⟩
  rw [map_add,← sub_sub]
  filter_upwards [he,A.finish,Lp.coeFn_sub (u b - D.VEmbed z) (D.VEmbed y)] with q hq hyq hsub
  rw [hsub,Pi.sub_apply,hq,hyq,sub_sub_cancel]

end NavierStokes.BoundaryDirection
