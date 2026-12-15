module

public import NavierStokes.Strong.Available
import Mathlib.Tactic.Positivity

/-! # Testing by a reversed solution and smoothing after switch-off -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open Linear Domain
variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}
    {F : NavierStokes.Force n}

variable {G : Background n} {q : Force D.Velocity a b} {m s M L : ℝ}

def TestResidual (D : Domain n) (hd : n = 2 ∨ n = 3) (a s : ℝ)
    (f g : ℝ → D.Velocity) (w v : ℝ → D.VGraph) : ℝ :=
  ∫ t, ⟪f t - g t,D.VEmbed (v (reflect a s t))⟫ -
    D.trilinear hd (w t) (w t) (v (reflect a s t)) ∂timeMeasure a s

def Tests (D : Domain n) (hd : n = 2 ∨ n = 3) (G : Background n) (a s : ℝ)
    (f g : ℝ → D.Velocity) (w : ℝ → D.VGraph) (L : ℝ) : Prop :=
  ∀ (y : D.VGraph) (v : ℝ → D.VGraph) (p : ℝ → D.Velocity), ‖D.VEmbed y‖ = 1 →
    Linear.Solution D.VEmbed (G.reversed D a s) a s y 0 v p →
    TestResidual D hd a s f g w v ≤ L

set_option maxHeartbeats 600000

theorem Perturbation.terminal (h : Perturbation hd (G.forward D) a b x f w d q m)
    (hp : Propagates w f a b) (ha : a ≤ s) (hb : s < b)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.forward D) s b M)
    (hf : ∀ᵐ r ∂timeMeasure s b, f r = 0)
    {u : ℝ → D.VGraph} {e : ℝ → D.Velocity}
    (k : Linear.Solution D.VEmbed (G.forward D) a s x g u e)
    (hu : u s = 0) (hL : 0 ≤ L) (ht : Tests D hd G a s f g w L) :
    ‖w b‖ ≤ 4 * Real.exp (M^2*(b-s)/2) * L / Real.sqrt (b-s) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨K,_,hr⟩ := reversed_bound G D a s
  have he := h.dual_bound ⟨ha,hb.le⟩ k hu (G.dual D a s) hr hL ht
  refine (h.smoothing hp ha hb le_rfl hB hf).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
    (Real.sqrt_nonneg _)

end NavierStokes.Strong
