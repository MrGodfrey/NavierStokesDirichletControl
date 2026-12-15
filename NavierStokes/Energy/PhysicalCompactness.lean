module

public import NavierStokes.Energy.AubinLions
public import NavierStokes.Equations.Weak

/-!
# Free physical Galerkin trajectories admit a common compact subsequence

The velocity representative is weakly continuous up to the endpoints.
The graph representative describes its weak spatial derivatives a.e.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

open Energy Energy.Galerkin

variable {d : ℕ} (D : Domain d) {a b ν : ℝ} {f : ℝ → D.VDual} {y : D.Velocity}

/-- Simultaneous limits along a common subsequence of the free approximations. -/
structure FreeLimit (hd : d = 2 ∨ d = 3) (ν : ℝ) (f : ℝ → D.VDual) (a b : ℝ)
    (y : D.Velocity) (w : ∀ n, ℝ → D.trial n) (φ : ℕ → ℕ)
    (u : ℝ → D.Velocity) (v : ℝ → D.VGraph) : Prop where
  approx : ∀ n, D.SolvesFree hd ν f a b y n (w n)
  uniform : ∀ n, lpNorm (fun t => D.trialLift n (w n t)) 2 (timeMeasure a b) ≤
    Real.sqrt (D.freeBudget ν a b f y / (ν / D.graphFactor))
  start : Tendsto (fun n => D.VEmbed (D.trialLift n (w n a))) atTop (𝓝 y)
  strict : StrictMono φ
  initial : u a = y
  weakOn : D.WeakOn u a b
  mass : MemLp u 2 (timeMeasure a b)
  strong : Tendsto (fun n => lpNorm
    (fun t => D.VEmbed (D.trialLift (φ n) (w (φ n) t)) - u t) 2 (timeMeasure a b)) atTop (𝓝 0)
  point : ∀ z : D.Velocity, TendstoUniformlyOn
    (fun n t => ⟪z, D.VEmbed (D.trialLift (φ n) (w (φ n) t))⟫)
    (fun t => ⟪z, u t⟫) atTop (Icc a b)
  graph : WeakL2 (timeMeasure a b) atTop (fun n t => D.trialLift (φ n) (w (φ n) t)) v
  identify : (fun t => D.VEmbed (v t)) =ᵐ[timeMeasure a b] u

set_option maxHeartbeats 600000 in
/-- Physical compactness using only the body force, viscosity, and datum. -/
theorem free_subsequence (hd : d = 2 ∨ d = 3) (hab : a ≤ b) (hν : 0 < ν)
    (hf : MemLp f 2 (timeMeasure a b)) (hy : y ∈ closure D.V) :
    ∃ (w : ∀ n, ℝ → D.trial n) (φ : ℕ → ℕ) (u : ℝ → D.Velocity) (v : ℝ → D.VGraph),
      D.FreeLimit hd ν f a b y w φ u v := by
  obtain ⟨w, v, hw, he, histart, _, hmass, hmem, hbound⟩ :=
    D.free_approximation hd hab hν hf hy
  have heq : v = fun n t => D.trialLift n (w n t) := funext fun n => funext (he n)
  subst v
  have hf' : MemLp f 2 (volume.restrict (Icc a b)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hf
  have hequi := D.free_pairing_equicontinuous hab hν hf' hw
  obtain ⟨φ, u, g, hφ, hu, hc, hm, hs, hp, hg, hident⟩ :=
    aubin_lions (V := D.VGraph) (H := D.Velocity) (i := D.massInclusion)
      (v := fun n t => D.trialLift n (w n t)) D.VEmbed_compact hequi hmem hbound
      (Real.sqrt_nonneg (D.freeBudget ν a b f y)) hmass
      (fun n => D.free_lift_continuous (hw n)) hab histart
  exact ⟨w, φ, u, g, hw, hbound, histart, hφ, hu, hc, hm, hs, hp, hg, hident⟩

end NavierStokes.Domain
