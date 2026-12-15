module

public import NavierStokes.Stokes.SaddleWeak

/-! # Stokes variational data and the scalar mean constraint -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

abbrev StokesX := D.H10Graph × D.Bulk ℝ
abbrev StokesDual := StrongDual ℝ D.StokesX

def stokesVelocity : D.StokesX →L[ℝ] D.H10Graph := ContinuousLinearMap.fst ℝ _ _
def stokesPressure : D.StokesX →L[ℝ] D.Bulk ℝ := ContinuousLinearMap.snd ℝ _ _
def stokesGradient : D.StokesX →L[ℝ] D.Derivs (Point d) := D.h10Gradient ∘L D.stokesVelocity
def stokesDivergence : D.StokesX →L[ℝ] D.Bulk ℝ := D.traceDerivs ∘L D.stokesGradient
def stokesMass : D.StokesX →L[ℝ] ℝ := D.scalarMass ∘L D.stokesPressure

def saddle : D.StokesX →L[ℝ] D.StokesDual :=
  (innerSL ℝ).bilinearComp D.stokesGradient D.stokesGradient -
    (innerSL ℝ).bilinearComp D.stokesPressure D.stokesDivergence +
    (innerSL ℝ).bilinearComp D.stokesDivergence D.stokesPressure +
    (innerSL ℝ).bilinearComp D.stokesMass D.stokesMass

theorem saddle_apply (U Z : D.StokesX) :
    D.saddle U Z = ⟪U.1.val.snd,Z.1.val.snd⟫ - ⟪U.2,D.traceDerivs Z.1.val.snd⟫ +
      ⟪D.traceDerivs U.1.val.snd,Z.2⟫ + D.scalarMass U.2 * D.scalarMass Z.2 := by
  rw [← Real.inner_apply]
  rfl

theorem saddle_decompose (B : D.StokesDual) :
    ∃ (F : StrongDual ℝ D.H10Graph) (g : D.Bulk ℝ), ∀ Z : D.StokesX,
      B Z = F Z.1 + ⟪g,Z.2⟫ := by
  let L := B ∘L ContinuousLinearMap.inr ℝ D.H10Graph (D.Bulk ℝ)
  refine ⟨B ∘L ContinuousLinearMap.inl ℝ D.H10Graph (D.Bulk ℝ),
    (toDual ℝ (D.Bulk ℝ)).symm L,fun Z => ?_⟩
  rw [toDual_symm_apply]
  change B Z = B (Z.1,0) + B (0,Z.2)
  rw [← map_add]
  simp

variable [NeZero d]

theorem prescribe_mass (p : D.MeanZero) (a : ℝ) :
    ∃ q : D.Bulk ℝ, D.scalarMass q = a ∧
      ∀ z : D.H10Graph, ⟪q,D.traceDerivs z.val.snd⟫ = ⟪p.val,D.traceDerivs z.val.snd⟫ := by
  refine ⟨p.val + (a / volume.real D.carrier) • D.scalarOne,?_,?_⟩
  · have hm : D.scalarMass p.val = 0 := p.property
    rw [map_add,hm,zero_add,map_smul,smul_eq_mul,D.scalarMass_one,
      div_mul_cancel₀ _ D.volume_real_pos.ne']
  · intro z
    rw [inner_add_left,real_inner_smul_left,
      show ⟪D.scalarOne,D.traceDerivs z.val.snd⟫ = 0 from D.traceDerivs_mass z,mul_zero,add_zero]

theorem saddle_surjective : Function.Surjective D.saddle := by
  intro B
  obtain ⟨F,g,hB⟩ := D.saddle_decompose B
  obtain ⟨u,p,hd,hu⟩ := D.solve_prescribed_divergence F ⟨D.centered g,D.centered_mass g⟩
  obtain ⟨q,hq,he⟩ := D.prescribe_mass p (D.scalarMass g / volume.real D.carrier)
  refine ⟨(u,q),ContinuousLinearMap.ext fun Z => ?_⟩
  have hd' : D.traceDerivs u.val.snd = D.centered g := congrArg Subtype.val hd
  rw [D.saddle_apply,hB]
  dsimp only
  rw [he,hu,hd',hq,D.centered_apply,inner_sub_left,real_inner_smul_left]
  change _ + (⟪g,Z.2⟫ - _ * D.scalarMass Z.2) + _ = _
  rw [add_assoc,sub_add_cancel]

end NavierStokes.Domain
