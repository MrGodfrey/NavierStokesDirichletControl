module

public import NavierStokes.Spaces.AreaAnnihilator
public import NavierStokes.Spaces.GaussGlobal

/-!
# H¹ Green identity and zero flux for normal wall controls
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} [NeZero d]

theorem directionLaw (D : Domain d) : Gauss.DirectionLaw D :=
  fun {_} hf v => Gauss.integral_direction D hf v

variable {D : Domain d}

theorem HasTrace.green {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {u : D.Velocity} {g : D.Derivs (Point d)} {h : D.Wall (Point d)}
    (hg : D.HasGrad u g) (ht : D.HasTrace u h) :
    (∫ x, φ x * ⟪D.normal x,h x⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ((∫ x, φ x * Gauss.weakDiv D g x ∂D.bulk) +
        ∫ x, ⟪gradient φ x,u x⟫ ∂D.bulk) :=
  Gauss.green D D.directionLaw hφ hg ht

theorem HasTrace.weakDiv_zero
    {u : D.Velocity} {g : D.Derivs (Point d)} {h : D.Wall (Point d)}
    (hg : D.HasGrad u g) (ht : D.HasTrace u h) (hu : D.DivFree u) :
    Gauss.weakDiv D g =ᵐ[D.bulk] 0 :=
  Gauss.weakDiv_zero D D.directionLaw hg ht hu

theorem HasTrace.flux_zero
    {u : D.Velocity} {h : D.Wall (Point d)} (ht : D.HasTrace u h) (hu : D.DivFree u) :
    (∫ x, ⟪h x,D.normal x⟫ ∂D.surface) = 0 :=
  Gauss.flux_zero D D.directionLaw ht hu

theorem HasTrace.green_divFree {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {u : D.Velocity} {h : D.Wall (Point d)} (ht : D.HasTrace u h) (hu : D.DivFree u) :
    (∫ x, φ x * ⟪D.normal x,h x⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ∫ x, ⟪gradient φ x,u x⟫ ∂D.bulk :=
  Gauss.green_divFree D D.directionLaw hφ ht hu

theorem normalWall_flux {u : D.Velocity} {a : D.Wall ℝ}
    (hu : D.DivFree u) (ht : D.HasTrace u (D.normalWall a)) :
    Integrable a D.surface ∧ (∫ x, a x ∂D.surface) = 0 :=
  Gauss.scalar_zero D D.directionLaw hu ht

theorem VNormal_flux {u : D.Velocity} {Γ : Set (Point d)}
    (hu : u ∈ D.VNormal Γ) :
    ∃ a : D.Wall ℝ, D.HasTrace u (D.normalWall a) ∧ D.OffPatchZero Γ a ∧
      Integrable a D.surface ∧ (∫ x, a x ∂D.surface) = 0 :=
  Gauss.normal_zero D D.directionLaw hu

theorem normal_path_flux {u : D.Path} {g : ℝ → D.Wall ℝ} {a b : ℝ}
    (hu : ∀ᵐ t ∂timeMeasure a b, D.DivFree (u t))
    (ht : ∀ᵐ t ∂timeMeasure a b, ∃ h : D.Wall (Point d),
      D.HasTrace (u t) h ∧ ∀ᵐ y ∂D.surface, h y = g t y • D.normal y) :
    ∀ᵐ t ∂timeMeasure a b, Integrable (g t) D.surface ∧ (∫ y, g t y ∂D.surface) = 0 :=
  Gauss.path_zero D D.directionLaw hu ht

theorem HasTrace.mem_H_iff {u : D.Velocity} {h : D.Wall (Point d)}
    (ht : D.HasTrace u h) :
    u ∈ D.H ↔ D.DivFree u ∧ D.componentWall h = 0 :=
  Gauss.mem_H_iff D D.directionLaw ht

theorem normalWall_mem_H_iff {u : D.Velocity} {a : D.Wall ℝ}
    (ht : D.HasTrace u (D.normalWall a)) (hd : D.DivFree u) :
    u ∈ D.H ↔ a = 0 :=
  Gauss.normal_mem_H_iff D D.directionLaw ht hd

end
end NavierStokes.Domain
