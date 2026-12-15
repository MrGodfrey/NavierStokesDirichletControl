module

public import NavierStokes.BoundaryDirection.WaveData
public import NavierStokes.BoundaryDirection.WaveGoal

/-! # Residual bounds for a fast field on any compact time window -/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Linear NormalWave Domain

variable {d : ℕ}

structure WaveEstimate (D : Domain d) (J : Set ℝ) (k : ℕ) (B δ : ℝ)
    (U E : SpaceTime d → Point d) where
  P : SpaceTime d → ℝ
  R₁ : ℝ → SpaceTime d → Point d
  R₂ : SpaceTime d → Point d
  smooth : ContDiff ℝ ∞ E
  pressure : ContDiff ℝ ∞ P
  linear : ContDiff ℝ ∞ R₁.uncurry
  odd : NormalOuter.Anti R₁
  higher : ContDiff ℝ ∞ R₂
  off : Quiet D J E
  off₁ : ∀ θ, Quiet D J (R₁ θ)
  off₂ : Quiet D J R₂
  div : ∀ t, ∀ x ∈ D.carrier, Piola.div (sectionAt E t) x = 0
  speed : ∀ t, ∀ x ∈ D.carrier, ‖E (t,x)‖ ≤ B*(Real.sqrt δ)⁻¹
  space : ∀ t, ∀ x ∈ D.carrier, JetBound 2 (sectionAt E t) x (B*(Real.sqrt δ)⁻¹*δ⁻¹^2)
  time : ∀ t, ∀ x ∈ D.carrier, ‖deriv (fun s => E (s,x)) t‖ ≤ B*(Real.sqrt δ)⁻¹*δ⁻¹^2
  residual : ∀ p : SpaceTime d → ℝ, ContDiff ℝ ∞ p → ∀ t, ∀ x ∈ D.carrier,
    D.pointNS (sectionAt (U+E)) (sectionAt (p+P)) t x - D.pointNS (sectionAt U) (sectionAt p) t x =
      NormalOuter.run δ R₁ (t,x) + R₂ (t,x)
  bound : ∀ t θ, ∀ j ≤ k, lpNorm (fun x => iteratedDeriv j (fun s => R₁ θ (s,x)) t) 2 D.bulk ≤ B
  weighted₁ : ∀ t, lpNorm (fun x => D.wallDist x • R₁ (t/δ^2) (t,x)) 2 D.bulk ≤ B*δ
  weighted₂ : ∀ t, lpNorm (fun x => D.wallDist x • R₂ (t,x)) 2 D.bulk ≤ B^2*Real.sqrt δ
  norm₂ : ∀ t, lpNorm (sectionAt R₂ t) 2 D.bulk ≤ B^2*(Real.sqrt δ)⁻¹

def WaveBounds {ι : Type} [Fintype ι] (D : Domain d) (T : D.TubeWidth)
    (a : ι → Tone) (l : ℕ) (M : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {J K k B U} {v : ι → Driver D J K} (X : Blocks T k M B U v),
    l+4 ≤ k → B ≤ 1 → ∀ δ ∈ Ioc (0:ℝ) 1,
    Nonempty (WaveEstimate D J l (C*B) δ U (X.field a δ))

end NavierStokes.BoundaryDirection
