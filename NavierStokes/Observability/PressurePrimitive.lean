module

public import NavierStokes.Observability.PressureFamily
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Time derivative of the pressure primitive

Smoothness on each compact time interval gives a local integrable
majorant for differentiation under the spatial integral. Derivatives
of the cutoff pressure test commute with the time derivative.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {I : Set ℝ} {u v p : ℝ → Point d → ℝ} {χ : Point d → ℝ} {t : ℝ}

theorem Regular.integral_deriv (D : Domain d) (hu : Regular I u) (ht : t ∈ I) :
    HasDerivAt (fun s => ∫ x, u s x ∂D.bulk) (∫ x, dt u t x ∂D.bulk) t := by
  obtain ⟨a,b,_,hn,hi⟩ := exists_Icc_mem_subset_of_mem_nhds (hu.isOpen.mem_nhds ht)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod D.compact_closure).exists_bound_of_continuousOn
    (hu.time_smooth.on_interval hi)
  have hb : ∀ᵐ x ∂D.bulk, ∀ s ∈ Icc a b, ‖dt u s x‖ ≤ C := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact fun s hs => hC (s,x) ⟨hs,subset_closure hx⟩
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (u s) D.bulk := by
    filter_upwards [hn] with s hs using (hu.slice (hi hs)).continuous.aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := u) (F' := dt u)
    hn hm (integrable_bulk D (hu.slice ht).continuous)
    (hu.time_smooth.slice ht).continuous.aestronglyMeasurable hb
    (integrable_const C) (ae_of_all _ fun x s hs => hu.time (hi hs) x)).2

theorem Regular.integral_cont (D : Domain d) (hu : Regular I u) :
    ContinuousOn (fun t => ∫ x, u t x ∂D.bulk) I :=
  fun _ ht => (hu.integral_deriv D ht).continuousAt.continuousWithinAt

theorem Regular.grad_mass (D : Domain d) (hu : Regular I u) :
    ContinuousOn (fun t => ∫ x, ‖gradient (u t) x‖^2 ∂D.bulk) I := by
  simpa only [dot_self] using (hu.dot hu).integral_cont D

theorem Regular.pair_deriv (D : Domain d) (hu : Regular I u) (hv : Regular I v)
    (ht : t ∈ I) :
    HasDerivAt (fun s => pair D (u s) (v s))
      (pair D (dt u t) (v t) + pair D (u t) (dt v t)) t := by
  have he (x) : dt (fun s y => u s y * v s y) t x =
      dt u t x * v t x + u t x * dt v t x :=
    ((hu.mul hv).time ht x).unique ((hu.time ht x).mul (hv.time ht x))
  have h := (hu.mul hv).integral_deriv D ht
  have hi : Integrable (fun x => dt u t x * v t x) D.bulk :=
    integrable_bulk D ((hu.time_smooth.slice ht).mul (hv.slice ht)).continuous
  have hj : Integrable (fun x => u t x * dt v t x) D.bulk :=
    integrable_bulk D ((hu.slice ht).mul (hv.time_smooth.slice ht)).continuous
  rw [funext he,integral_add hi hj] at h
  exact h

theorem Regular.test (hp : Regular I p) (hχ : ContDiff ℝ ∞ χ) (i : Fin d) :
    Regular I (fun t => pTest χ (p t) i) := by
  have hc : Regular I (fun _ => χ) :=
    ⟨hp.isOpen,fun s _ x => hχ.contDiffAt.comp (s,x) contDiffAt_snd⟩
  exact hc.mul (hp.diff i)

theorem Regular.test_time (hp : Regular I p) (hχ : ContDiff ℝ ∞ χ) (i : Fin d)
    (ht : t ∈ I) :
    dt (fun s => pTest χ (p s) i) t = pTest χ (dt p t) i := by
  funext x
  exact ((hp.test hχ i).time ht x).unique ((hp.diff_time ht i x).const_mul (χ x))

variable {U : ℝ → Components d}

/-- The time jet in component notation. -/
def componentTime (U : ℝ → Components d) (t : ℝ) : Components d :=
  fun i => dt (fun s => U s i) t

/-- Primitive to be differentiated in the interior test. -/
def pPrimitive (D : Domain d) (χ : Point d → ℝ) (U : ℝ → Components d)
    (p : ℝ → Point d → ℝ) (t : ℝ) :=
  vecPair D (U t) (pTest χ (p t))

def pCorrection (D : Domain d) (χ : Point d → ℝ) (U : ℝ → Components d)
    (p : ℝ → Point d → ℝ) (t : ℝ) :=
  vecPair D (componentTime U t) (pTest χ (p t)) + vecPair D (U t) (pTest χ (dt p t))

theorem primitive_deriv (D : Domain d) (hu : ∀ i, Regular I (fun t => U t i))
    (hp : Regular I p) (hχ : ContDiff ℝ ∞ χ) (ht : t ∈ I) :
    HasDerivAt (pPrimitive D χ U p) (pCorrection D χ U p t) t := by
  unfold pPrimitive pCorrection vecPair
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := (hu i).pair_deriv D (hp.test hχ i) ht
  rw [hp.test_time hχ i ht] at h
  exact h

theorem correction_cont (D : Domain d) (hu : ∀ i, Regular I (fun t => U t i))
    (hp : Regular I p) (hχ : ContDiff ℝ ∞ χ) : ContinuousOn (pCorrection D χ U p) I := by
  have h₁ (i) := ((hu i).time_smooth.mul (hp.test hχ i)).integral_cont D
  have h₂ (i) := ((hu i).mul (hp.time_smooth.test hχ i)).integral_cont D
  exact (continuousOn_finsetSum _ (fun i _ => h₁ i)).add
    (continuousOn_finsetSum _ (fun i _ => h₂ i))

end NavierStokes.Observability.Heat
