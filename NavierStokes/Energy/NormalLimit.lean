module

public import NavierStokes.Energy.NormalFour
public import NavierStokes.Energy.MixedDynamics
public import NavierStokes.Energy.WeakPaths
public import NavierStokes.Equations.Weak

/-!
# Common limits of the mixed Galerkin approximations
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

open Energy

variable {d : ℕ} [NeZero d] (D : Domain d) (Γ : Set (Point d))

/-- All limiting statements use one and the same subsequence. -/
structure NormalLimit (hd : d = 2 ∨ d = 3) (a b : ℝ)
    (y : D.Velocity) (w : ∀ n, ℝ → D.mixedTrial Γ n) (φ : ℕ → ℕ)
    (u : ℝ → D.Velocity) (v : ℝ → D.NormalGraph Γ) : Prop where
  approx : ∀ n, D.SolvesMixed Γ hd a b y n (w n)
  uniform : ∀ n, lpNorm (fun t => D.mixedLift Γ n (w n t)) 2 (timeMeasure a b) ≤
    Real.sqrt ((b-a+1/2) * ‖y‖ ^ 2)
  start : Tendsto (fun n => D.normalEmbed Γ (D.mixedLift Γ n (w n a))) atTop (𝓝 y)
  strict : StrictMono φ
  initial : u a = y
  weakOn : D.WeakOn u a b
  mass : MemLp u 2 (timeMeasure a b)
  strong : Tendsto (fun n => lpNorm
    (fun t => D.normalEmbed Γ (D.mixedLift Γ (φ n) (w (φ n) t)) - u t) 2 (timeMeasure a b)) atTop (𝓝 0)
  point : ∀ z : D.Velocity, TendstoUniformlyOn
    (fun n t => ⟪z, D.normalEmbed Γ (D.mixedLift Γ (φ n) (w (φ n) t))⟫)
    (fun t => ⟪z, u t⟫) atTop (Icc a b)
  graph : WeakL2 (timeMeasure a b) atTop (fun n t => D.mixedLift Γ (φ n) (w (φ n) t)) v
  identify : (fun t => D.normalEmbed Γ (v t)) =ᵐ[timeMeasure a b] u

variable {D Γ} {a b : ℝ} {hd : d = 2 ∨ d = 3} {y : D.Velocity}
  {w : ∀ n, ℝ → D.mixedTrial Γ n} {φ : ℕ → ℕ} {u : ℝ → D.Velocity}
  {v : ℝ → D.NormalGraph Γ}

set_option maxHeartbeats 600000 in
theorem NormalLimit.four (h : D.NormalLimit Γ hd a b y w φ u v) :
    Tendsto (fun n => lpNorm
      (fun t => D.normalEmbedFour Γ hd (D.mixedLift Γ (φ n) (w (φ n) t)) -
        D.normalEmbedFour Γ hd (v t)) 2 (timeMeasure a b)) atTop (𝓝 0) := by
  refine D.normal_path_four_tendsto Γ hd h.graph.mem h.graph.limit (fun n => h.uniform (φ n)) ?_
  refine h.strong.congr' (Filter.Eventually.of_forall fun n => ?_)
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [h.identify] with t ht
  exact congrArg (fun x => D.normalEmbed Γ (D.mixedLift Γ (φ n) (w (φ n) t)) - x) ht.symm

end NavierStokes.Domain
