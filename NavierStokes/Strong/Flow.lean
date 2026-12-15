module

public import NavierStokes.Strong.Tools
public import NavierStokes.Stokes.Primitive
import Mathlib.Tactic.Linarith

/-! # The linear Stokes solution as a pair of bounded operators -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open Stokes

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}

structure LinearFlow (i : V →L[ℝ] H) (a b : ℝ) where
  ordered : a ≤ b
  state : Data V H a b →L[ℝ] C(Icc a b,V)
  rate : Data V H a b →L[ℝ] Force H a b
  state_le : ‖state‖ ≤ 2
  rate_le : ‖rate‖ ≤ 2
  solution : ∀ z, StrongSolution i a b z.1 z.2 (path ordered (state z)) (rate z)

omit [CompleteSpace V] [CompleteSpace H] in
theorem change_representatives {x : V} {f d g e : ℝ → H} {w u : ℝ → V} (hab : a ≤ b)
    (h : StrongSolution i a b x f w d) (hw : EqOn w u (Icc a b))
    (hf : f =ᵐ[timeMeasure a b] g) (hd : d =ᵐ[timeMeasure a b] e) :
    StrongSolution i a b x g u e := by
  refine ⟨(hw (left_mem_Icc.mpr hab)).symm.trans h.initial,h.continuous.congr hw.symm,
    h.rate.ae_eq hd,?_,?_⟩
  · intro t ht
    rw [← hw ht,h.primitive t ht, integral_congr_ae (ae_mono
      (Energy.timeMeasure_Ioc_le (show a ≤ a from le_rfl) ht.2) hd)]
  · filter_upwards [h.equation,hf,hd,ae_restrict_mem measurableSet_Ioo] with t ht hf' hd' hm z
    rw [← hw (Ioo_subset_Icc_self hm),← hf',← hd']
    exact ht z

omit [CompleteSpace V] [CompleteSpace H]

variable (A : LinearFlow i a b)

def LinearFlow.velocity (z : Data V H a b) : ℝ → V := path A.ordered (A.state z)

theorem LinearFlow.continuous (z : Data V H a b) :
    Continuous (A.velocity z) := path_continuous _ _

theorem LinearFlow.velocity_le (z : Data V H a b) (t : ℝ) :
    ‖A.velocity z t‖ ≤ 2 * ‖z‖ :=
  (path_bound _ _ _).trans ((A.state.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right A.state_le (norm_nonneg z)))

theorem LinearFlow.add (x y : Data V H a b) (t : ℝ) :
    A.velocity (x+y) t = A.velocity x t + A.velocity y t := by
  rw [LinearFlow.velocity,map_add]
  rfl

theorem LinearFlow.smul (c : ℝ) (x : Data V H a b) (t : ℝ) :
    A.velocity (c • x) t = c • A.velocity x t := by
  rw [LinearFlow.velocity,map_smul]
  rfl

def LinearFlow.elliptic : Data V H a b →L[ℝ] Force H a b :=
  ContinuousLinearMap.snd ℝ V _ - A.rate

theorem LinearFlow.elliptic_le (z : Data V H a b) :
    ‖A.elliptic z‖ ≤ 3 * ‖z‖ := by
  have he : ‖A.rate z‖ ≤ 2 * ‖z‖ :=
    (A.rate.le_opNorm _).trans (mul_le_mul_of_nonneg_right A.rate_le (norm_nonneg z))
  change ‖z.2 - A.rate z‖ ≤ _
  linarith only [norm_sub_le z.2 (A.rate z),norm_snd_le z,he]

end NavierStokes.Strong
