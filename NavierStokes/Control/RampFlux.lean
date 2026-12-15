module

public import NavierStokes.Control.RampWall
public import NavierStokes.Spaces.AreaFlux
public import NavierStokes.Pressure.LiftCorrection

/-!
# Normal ramps with the flux condition derived from the velocity

The zero integral of the scalar trace follows from the H¹ Green identity.
The time dependent correction needs a graph representative only almost everywhere.
-/

@[expose] public section

open Set MeasureTheory Filter

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] {D : Domain d} {Γ : Set (Point d)} {v y : D.Velocity}
  {a : D.Wall ℝ} {u : D.Path} {h T : ℝ} {z : ℝ → D.VGraph}

theorem ramp_normal_of_trace (hv : v ∈ D.V) (hy : y ∈ D.VNormal Γ)
    (ha : D.HasTrace y (D.normalWall a)) (hT : 0 < T)
    (hz : MemLp z 2 (timeMeasure 0 T))
    (he : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (z t) = (u - liftPath v y h) t)
    (h₀ : u 0 = v) (hc : ContinuousWithinAt u (Icc 0 T) 0) (hw : D.WeakOn u 0 T)
    (hp : ∃ p : D.Pressure 0 T, Momentum u 0 p) :
    D.NormalControlled Γ v (rampControl a h) u 0 T :=
  ramp_normalControlled hv hy ha (normalWall_flux hy.1 ha).2 hT hz he h₀ hc hw hp

theorem ramp_normal_exists (hv : v ∈ D.V) (hy : y ∈ D.VNormal Γ)
    (hT : 0 < T) (hz : MemLp z 2 (timeMeasure 0 T))
    (he : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (z t) = (u - liftPath v y h) t)
    (h₀ : u 0 = v) (hc : ContinuousWithinAt u (Icc 0 T) 0) (hw : D.WeakOn u 0 T)
    (hp : ∃ p : D.Pressure 0 T, Momentum u 0 p) :
    ∃ a : D.Wall ℝ, D.HasTrace y (D.normalWall a) ∧ D.OffPatchZero Γ a ∧
      D.NormalControlled Γ v (rampControl a h) u 0 T := by
  obtain ⟨a,ha,ho,_,hf⟩ := VNormal_flux hy
  exact ⟨a,ha,ho,ramp_normalControlled hv hy ha hf hT hz he h₀ hc hw hp⟩

end NavierStokes.Domain

namespace NavierStokes.Pressure

variable {d : ℕ} {D : Domain d} {hd : d = 2 ∨ d = 3} {h T : ℝ}
  {w : D.VGraph} {y : D.gradientGraph (Point d)} {z : ℝ → D.VGraph} {u : D.Path}
  {Γ : Set (Point d)}

/-- The weak correction equation supplies the pressure. No independent pressure
or boundary-flux hypothesis is required. -/
theorem LiftWeak.normalControlled (H : LiftWeak hd w y h z T) (hh : 0 < h) (hT : h ≤ T)
    (hy : y.val.fst ∈ D.VNormal Γ) (hz : MemLp z 2 (timeMeasure 0 T))
    (he : ∀ᵐ t ∂timeMeasure 0 T,
      D.VEmbed (z t) = (u - Domain.liftPath (D.VEmbed w) y.val.fst h) t)
    (h₀ : u 0 = D.VEmbed w) (hc : ContinuousWithinAt u (Icc 0 T) 0)
    (hw : D.WeakOn u 0 T) :
    ∃ a : D.Wall ℝ, D.HasTrace y.val.fst (D.normalWall a) ∧ D.OffPatchZero Γ a ∧
      D.NormalControlled Γ (D.VEmbed w) (Domain.rampControl a h) u 0 T := by
  let _ : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  exact Domain.ramp_normal_exists (D.VEmbed_mem w) hy (hh.trans_le hT) hz he h₀ hc hw
    (H.momentum hh hT hy.1 hz he)

end NavierStokes.Pressure
