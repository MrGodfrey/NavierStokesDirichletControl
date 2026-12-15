module

public import NavierStokes.Pressure.TestPathSpace
import Mathlib.Tactic.Ring

/-!
# Recovering distributional pressure from the graph equation

The weak path in the graph is allowed to represent the specified
velocity only almost everywhere. No value of its gradient is needed at
exceptional times.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {a b : ℝ} {u : D.Path} {f : Force d}
  {hd : d = 2 ∨ d = 3} {v : ℝ → D.VGraph} {F : ℝ → D.VDual}

theorem testPath_time_pair (X : Fin d → D.Test a b) (hx : divTest X = 0)
    (w : D.Velocity) (t : ℝ) :
    ⟪D.VEmbed (deriv (testPath X hx) t), w⟫ =
      ∑ i, ∫ x, w x i * Domain.dt (X i) (t,x) ∂D.bulk := by
  rw [testPath_deriv, real_inner_comm]
  exact testVelocity_inner _ w t

theorem testPath_action (hd : d = 2 ∨ d = 3) (hf : Continuous f)
    (X : Fin d → D.Test a b) (hx : divTest X = 0)
    (t : ℝ) (w : D.VGraph) (hw : D.VEmbed w = u t) :
    action u f X t =
      -⟪D.VEmbed (deriv (testPath X hx) t), D.VEmbed w⟫ +
        ⟪(testPath X hx t).val.snd, w.val.snd⟫ + D.trilinear hd w w (testPath X hx t) -
        (∫ x, ⟪f (t,x), D.VEmbed (testPath X hx t) x⟫ ∂D.bulk) := by
  rw [testPath_time_pair X hx (D.VEmbed w) t,
    testPath_viscosity, testPath_convection, testPath_body X hx hf]
  simp only [action, tested_slice _ _ hf, hw, coefficient_apply,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

theorem GraphWeak.momentum (h : GraphWeak hd v F a b) (hu : MemLp u 2 (timeMeasure a b))
    (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t) (hf : Continuous f)
    (hF : ∀ᵐ t ∂timeMeasure a b, ∀ z : D.VGraph,
      F t z = ∫ x, ⟪f (t,x), D.VEmbed z x⟫ ∂D.bulk) :
    ∃ p : D.Pressure a b, Domain.Momentum u f p := by
  apply (evolution_iff hu hf).mpr
  intro X hx
  rw [← action_integral]
  obtain ⟨hc, hs⟩ := testPath_support X hx
  refine (integral_congr_ae ?_).trans (h _ (testPath_smooth X hx) hc hs)
  filter_upwards [he, hF] with t ht ht'
  rw [testPath_action hd hf X hx t (v t) ht, ht']

theorem GraphWeak.momentum_zero (h : GraphWeak hd v 0 a b) (hu : MemLp u 2 (timeMeasure a b))
    (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t) :
    ∃ p : D.Pressure a b, Domain.Momentum u 0 p := by
  exact h.momentum hu he continuous_zero (ae_of_all _ fun _ _ => by simp)

theorem bodySlice_mem (D : Domain d) (hf : Continuous f) (t : ℝ) :
    MemLp (fun x => f (t,x)) 2 D.bulk :=
  D.continuous_mem_bulk (hf.comp (continuous_const.prodMk continuous_id))

/-- The spatial L² class of a continuous force at a prescribed time. -/
def bodySlice (D : Domain d) (hf : Continuous f) (t : ℝ) : D.Velocity :=
  (bodySlice_mem D hf t).toLp _

theorem bodySlice_ae (D : Domain d) (hf : Continuous f) (t : ℝ) :
    ⇑(bodySlice D hf t) =ᵐ[D.bulk] fun x => f (t,x) :=
  (bodySlice_mem D hf t).coeFn_toLp

def bodyLoad (D : Domain d) (hf : Continuous f) (t : ℝ) : D.VDual :=
  D.load (bodySlice D hf t)

theorem bodyLoad_apply (D : Domain d) (hf : Continuous f) (t : ℝ) (z : D.VGraph) :
    bodyLoad D hf t z = ∫ x, ⟪f (t,x), D.VEmbed z x⟫ ∂D.bulk := by
  rw [bodyLoad, D.load_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bodySlice_ae D hf t] with x hx
  rw [hx]

theorem GraphWeak.momentum_body {hf : Continuous f} (h : GraphWeak hd v (bodyLoad D hf) a b)
    (hu : MemLp u 2 (timeMeasure a b)) (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t) :
    ∃ p : D.Pressure a b, Domain.Momentum u f p :=
  h.momentum hu he hf (ae_of_all _ (bodyLoad_apply D hf))

end
end NavierStokes.Pressure
