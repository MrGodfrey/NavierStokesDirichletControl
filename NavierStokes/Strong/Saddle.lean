module

public import NavierStokes.Strong.Spatial
public import NavierStokes.Stokes.SaddleLoad
public import NavierStokes.Energy.PhysicalStage

/-! # Removing the mass term to use stationary Stokes regularity -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong


variable {n : ℕ} {D : Domain n}

variable [NeZero n]

theorem shifted_load (D : Domain n) (g : D.Velocity) :
    (D.stokesSolve (g - D.VEmbed (D.VAdjoint g))).1 = D.vToDirichlet (D.VAdjoint g) := by
  apply D.stokesSolve_of_test
  intro z
  have he : ⟪D.VAdjoint g,z⟫ = ⟪g,D.VEmbed z⟫ := D.load_apply g z
  rw [D.VGraph_inner] at he
  rw [inner_sub_left]
  exact eq_sub_of_add_eq' he

theorem StokesH2.of_saddle
    (h : ∀ (f : D.Velocity) (j : Fin n), D.H1 ((D.stokesSolve f).1.val.snd j)) :
    StokesH2 D := by
  intro g j
  have he := h (g - D.VEmbed (D.VAdjoint g)) j
  rw [shifted_load] at he
  exact he

end NavierStokes.Strong
