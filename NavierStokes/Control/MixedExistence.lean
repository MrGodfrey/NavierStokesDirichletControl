module

public import NavierStokes.Control.MixedWall
public import NavierStokes.Energy.NormalCompactness
public import NavierStokes.Energy.NormalEnergy
public import NavierStokes.Energy.MixedTestEquation
public import NavierStokes.Pressure.LiftMomentum
public import NavierStokes.Spaces.TangentDensity
public import NavierStokes.Equations.Tracking

/-!
# Free normal motion from data in the full admissible L² space

At a strong time the trajectory may be stopped. The scalar control
and the distributional pressure have already been reconstructed on
the full interval, so its endpoint is a genuine reachable state.
-/

@[expose] public section

open Set MeasureTheory

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
    {Γ : Set (Point d)} {x : D.Velocity} {T : ℝ}

include hd in
theorem exists_mixed (hT : 0 < T) (hx : x ∈ D.L2Gamma Γ) :
    ∃ (c : ℝ → D.Wall ℝ) (u : D.Path), D.NormalControlled Γ x c u 0 T ∧
      ∀ᵐ t ∂timeMeasure 0 T, ContinuousWithinAt u (Icc 0 T) t ∧ u t ∈ D.VNormal Γ := by
  let _ : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  rw [← D.closure_VNormal_eq_L2Gamma Γ] at hx
  obtain ⟨w,k,u,v,H⟩ := D.normal_subsequence Γ hd hT.le hx
  have hp := (H.fullWeak hT.le).momentum H.mass H.identify
    (ae_of_all _ fun t => D.normalEmbed_divFree Γ (v t))
  obtain ⟨c,hc⟩ := D.mixed_normalControlled hT H.graph.limit H.identify H.initial
    (H.strong_initial hT.le) H.weakOn hp
  exact ⟨c,u,hc,(H.strong_ae hT.le).and H.normal_ae⟩

include hd in
theorem reach_normal (hT : 0 < T) (hx : x ∈ D.L2Gamma Γ) :
    ∃ t ∈ Ioo 0 T, ∃ y ∈ D.VNormal Γ, D.NormalReach Γ t x y := by
  obtain ⟨c,u,hc,ha⟩ := D.exists_mixed hd hT hx
  obtain ⟨t,ht,hct,hyt⟩ := exists_time ha le_rfl hT le_rfl
  exact ⟨t,ht,u t,hyt,c,u,hc.shorten ht.2.le,hct.mono (Icc_subset_Icc le_rfl ht.2.le),rfl⟩

end NavierStokes.Domain
