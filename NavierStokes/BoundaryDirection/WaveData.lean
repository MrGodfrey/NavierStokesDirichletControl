module

public import NavierStokes.BoundaryDirection.WaveLine
public import NavierStokes.NormalOuter.Primitive
public import NavierStokes.NormalOuter.Residual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Verification of the assumptions of the outer pressure and residual calculation -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection.Blocks

open Linear NormalWave NormalOuter

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k l : ℕ} {B M δ : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d}

variable (X : Blocks T k M B U v) (a : ι → Tone)

def outerBound (a : ι → Tone) (M : ℝ) :=
  max (max M (leadCost a*M)) (max (geoCost a*M)
    (max (correctCost a*M) ((secondCost a+thirdCost a)*M)))

theorem outerBound_ge (a : ι → Tone) (M : ℝ) : M ≤ outerBound a M :=
  (le_max_left ..).trans (le_max_left ..)

theorem outer_data (hk : l+2 ≤ k) (hB : B ≤ 1) (hδ : δ ∈ Ioc 0 1) :
    Data D J l (outerBound a M) B U (X.leading a δ) (X.harmonic a) (X.higher a δ)
        (X.correction a δ) (X.potential a δ) (X.pressure a) (X.higherPotential a δ)
        (X.projection a δ) ∧
    AngleBound D (X.leading a δ) (outerBound a M*B) ∧
    AngleBound D (X.harmonic a) (outerBound a M*B) ∧
    AngleBound D (X.higher a δ) (outerBound a M*B) ∧
    AngleBound D (X.correction a δ) (outerBound a M*B) := by
  have h₁ : leadCost a*M ≤ outerBound a M := (le_max_right ..).trans (le_max_left ..)
  have h₂ : geoCost a*M ≤ outerBound a M := (le_max_left ..).trans (le_max_right ..)
  have h₃ : correctCost a*M ≤ outerBound a M :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have h₄ : (secondCost a+thirdCost a)*M ≤ outerBound a M :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hm := outerBound_ge a M
  have hM := (zero_le_one.trans X.positive).trans hm
  have hb := X.nonneg
  have hd : ‖δ‖ ≤ 1 := (Real.norm_of_nonneg hδ.1.le).le.trans hδ.2
  have hr : ‖Real.sqrt δ‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt hδ.2
  have hA := (X.lead_bound a hd).mono (mul_le_mul_of_nonneg_right h₁ hb)
  have hL := (X.geo_bound a).mono (mul_le_mul_of_nonneg_right h₂ hb)
  have hH := (X.correction_bound a hd).mono (mul_le_mul_of_nonneg_right h₃ hb)
  have hW := (X.higher_bound a hB hr).mono (mul_le_mul_of_nonneg_right h₄ (sq_nonneg B))
  have hh := hW.angle.mono (mul_le_mul_of_nonneg_left (pow_le_of_le_one hb hB (by decide : 2 ≠ 0)) hM)
  exact ⟨⟨X.compact,X.smooth,fun t ht x hx => ((X.bound t ht x hx).lower hk).mono hm,
    hA.toHarmonic.lower hk,hL.toHarmonic.lower hk,hW.toHarmonic.lower hk,
    hH.toCorrects.lower hk,Anti.sum (fun i => (X.line i).lead_odd (a i) δ),
    Anti.sum (fun i => (X.line i).geo_odd (a i))⟩,hA.angle.bound,hL.angle.bound,hh.bound,hH.angle.bound⟩

end NavierStokes.BoundaryDirection.Blocks
