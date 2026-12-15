module

public import NavierStokes.Remainder.Evolution
public import NavierStokes.Energy.SmoothingDeriv
public import NavierStokes.Energy.GraphTestStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An admissible corrected test based on a scaled form graph

Using the kernel of (u,v) ↦ δu-iv avoids a separate spectral truncation.
The second coordinate measures the full form norm, and the correction
can be tested against the unprojected evolution.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

open Energy

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : V →L[ℝ] H) {δ t a b : ℝ}

def graph (δ : ℝ) : Submodule ℝ (WithLp 2 (H × V)) :=
  (δ • WithLp.fstL 2 ℝ H V - i ∘L WithLp.sndL 2 ℝ H V).ker

instance (δ : ℝ) : CompleteSpace (graph i δ) :=
  completeSpace_coe_iff_isComplete.mpr
    (δ • WithLp.fstL 2 ℝ H V - i ∘L WithLp.sndL 2 ℝ H V).isClosed_ker.isComplete

section
omit [CompleteSpace V] [CompleteSpace H]

theorem graph_mem (v : V) (δ : ℝ) :
    WithLp.toLp 2 (i v,δ • v) ∈ graph i δ := by
  change δ • i v - i (δ • v) = 0
  rw [map_smul,sub_self]

theorem test_mem (hδ : 0 < δ) (u : H) (v : V)
    (h : WithLp.toLp 2 (u,δ • v) ∈ graph i δ) : i v = u := by
  change δ • u - i (δ • v) = 0 at h
  rw [map_smul,sub_eq_zero] at h
  simpa only [inv_smul_smul₀ hδ.ne'] using congrArg (δ⁻¹ • ·) h.symm

end

def corrected (δ : ℝ) (P : ℝ → H →L[ℝ] H) (w : ℝ → V) (t : ℝ) :=
  modifiedEnergy (graph i δ) δ (P t) (i (w t))

theorem corrected_bounds {P : ℝ → H →L[ℝ] H} {w : ℝ → V} (hδ : 0 < δ)
    (hp : δ * ‖P t‖ ≤ 1/4) :
    ‖i (w t)‖^2/4 ≤ corrected i δ P w t ∧ corrected i δ P w t ≤ 3*‖i (w t)‖^2/4 :=
  modifiedEnergy_bounds _ (by rwa [abs_of_pos hδ]) _

theorem corrected_rate {P : ℝ → H →L[ℝ] H} {w : ℝ → V} {d : H} {R A : H →L[ℝ] H}
    (hδ : 0 < δ) (hw : HasDerivAt (i ∘ w) d t)
    (hp : HasDerivAt P (R + (δ^2)⁻¹ • A) t) (hs : (P t).toLinearMap.IsSymmetric) :
    ∃ z : V, ‖i z‖ ≤ 2*δ*‖P t‖*‖i (w t)‖ ∧ ‖z‖ ≤ 2*‖P t‖*‖i (w t)‖ ∧
      |deriv (corrected i δ P w) t -
        (⟪d,i (w t) + i z⟫ + δ⁻¹ * ⟪A (i (w t)),i (w t)⟫)| ≤
        2*‖A‖*‖w t‖*‖i (w t)‖ + δ*‖R‖*‖i (w t)‖^2 := by
  let M := graph i δ
  obtain ⟨hu,z,hz,hb⟩ := correctionTest_bounds M hδ zero_le_one (P t) (i (w t))
  have he := test_mem i hδ _ _ hz
  have hm := modifiedEnergy_cancellation M hδ hw hp hs (phase_scale_sq hδ) (graph_mem i (w t) δ)
  refine ⟨z,?_,?_,?_⟩
  · rw [he]
    simpa only [mul_one] using hu
  · simpa only [mul_one] using hb
  · rw [he]
    unfold corrected
    simpa only [one_mul,abs_of_pos hδ,Function.comp_apply] using hm

end NavierStokes.Remainder
