module

public import NavierStokes.Three.Data
public import NavierStokes.Three.WallPoint
public import NavierStokes.Linear.SmoothingGap

/-! Short-time physical response needed in the three-dimensional tracking step. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

open Strong Pressure Iteration
variable [Fintype ι] [Fintype J]

abbrev dim3 : (3:ℕ)=2 ∨ (3:ℕ)=3 := Or.inr rfl

def StrongGap (G : Background 3) (M : Exterior D Q ι) (T : D.TubeWidth) (l : J → ℕ)
    (s t : ℝ) : Prop :=
  ∃ L ε κ : ℝ, 0 ≤ L ∧ 0 < ε ∧ 0 < κ ∧ ∀ {a h B δ : ℝ},
    s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → B ∈ Icc 0 1 →
    δ ∈ Ioc 0 1 → δ ≤ ε → B*δ⁻¹^18 ≤ 1 →
    ∀ {α : ι → Smooth ℝ} {W : J → Wave D (Ioo a (a+2*h/3)) Q 2}
      {f g : Fin 3 → Smooth (SpaceTime 3)} {p F : Smooth (SpaceTime 3)}
      {E : Fin 3 → Smooth (SpaceTime 3)},
    Data M T 3 B δ α W f g p F E →
    ∀ {x : D.VGraph} {w : ℝ → D.VGraph} {e : D.Path}
      {P : Strong.Force D.Velocity a (a+h)},
    ‖x‖ ≤ B^2 →
    let hf := (singleForce_smooth 2 (M.control α δ l W F)).continuous
    let m := max ‖x‖ ‖body D hf a (a+h)‖
    ‖body D hf a (a+h)‖ ≤ 1 → m^2 ≤ B*δ*√δ →
    Perturbation dim3 (G.forward D) a (a+h) x (bodySlice D hf) w e P m →
    Propagates w (bodySlice D hf) a (a+h) →
      ∃ (Z : D.Path) (V : ℝ → Point 3 → Point 3), ContDiff ℝ ∞ V.uncurry ∧
        (∀ τ ∈ Ioo a (a+3*h/4), LayerSize T κ δ (L*B) (V τ)) ∧
        (∀ τ ∈ Ioo a (a+3*h/4), ⇑(Z τ) =ᵐ[D.bulk]
          M.outer T α δ τ + signal l W (δ^4) τ + V τ) ∧
        (∀ τ ∈ Ioo a (a+3*h/4), ‖D.massInclusion (w τ)-Z τ‖ ≤ L*B*δ*√δ*h⁻¹) ∧
        (∀ τ ∈ Ioo (a+3*h/4) (a+7*h/8), ‖w τ‖ ≤ L*B*δ*√δ*h⁻¹)

end NavierStokes.Three
