module

public import NavierStokes.Stokes.Calculus
import Mathlib.Tactic.Linarith

/-!
# Exact form-norm balance for strong solutions

This proof works in a possibly larger ambient Hilbert space. Only
the derivative needs to converge to its own spectral limit. Testing
the projected load against a projected derivative removes the former
projection exactly, including for nonsolenoidal forces.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Stokes.StrongSolution

open Energy Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace V] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ} {x : V} {f d : ℝ → H} {w : ℝ → V}
    (hc : IsCompactOperator i) (hi : Function.Injective i)

include hi in
theorem truncated_work (h : StrongSolution i a b x f w d)
    (hf : MemLp f 2 (timeMeasure a b)) (hab : a ≤ b) (n : ℕ) :
    let g := (h.rate.continuousLinearMap_comp (projectH hc n)).toLp _
    ‖projectV hc n (w b)‖^2 + 2 * ‖g‖^2 =
      ‖projectV hc n x‖^2 + 2 * ⟪g,hf.toLp f⟫ := by
  have hg : MemLp (projectH hc n ∘ d) 2 (timeMeasure a b) := h.rate.continuousLinearMap_comp (projectH hc n)
  have hk : MemLp (projectH hc n ∘ f) 2 (timeMeasure a b) := hf.continuousLinearMap_comp (projectH hc n)
  have he := (h.truncate hc hi hab n).energy hk (right_mem_Icc.mpr hab)
  rw [← norm_sq_interval hg hab,← norm_sq_interval (hg.sub hk) hab,
    ← norm_sq_interval hk hab,hg.toLp_sub hk,norm_sub_sq_real,Function.comp_apply] at he
  have ht : ⟪hg.toLp _,hk.toLp _⟫ = ⟪hg.toLp _,hf.toLp _⟫ := by
    rw [inner_toLp_eq_integral hg hk,inner_toLp_eq_integral hg hf]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [Function.comp_apply,project_test hc,projectH_fix hc n (projectH_mem hc n _)]
  rw [ht] at he
  change ‖projectV hc n (w b)‖^2 + 2 * ‖hg.toLp _‖^2 =
    ‖projectV hc n x‖^2 + 2 * ⟪hg.toLp _,hf.toLp f⟫
  linarith only [he]

include hc hi in
theorem work (h : StrongSolution i a b x f w d)
    (hf : MemLp f 2 (timeMeasure a b)) (hab : a ≤ b) :
    ‖w b‖ ^ 2 + 2 * ‖h.rate.toLp d‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * ⟪h.rate.toLp d,hf.toLp f⟫ := by
  have hd := project_L2 hc hi h.rate (h.rate_mem hab)
  have hw := (projectV_tendsto hc hi (w b)).norm.pow 2
  have hx := (projectV_tendsto hc hi x).norm.pow 2
  refine tendsto_nhds_unique ((hw.add ((hd.norm.pow 2).const_mul 2)).congr
    (fun n => h.truncated_work hc hi hf hab n)) ?_
  exact hx.add ((hd.inner tendsto_const_nhds).const_mul 2)

include hc hi in
theorem energy (h : StrongSolution i a b x f w d)
    (hf : MemLp f 2 (timeMeasure a b)) (hab : a ≤ b) :
    ‖w b‖^2 + ‖h.rate.toLp d‖^2 + ‖(h.rate.sub hf).toLp (d-f)‖^2 =
      ‖x‖^2 + ‖hf.toLp f‖^2 := by
  rw [h.rate.toLp_sub hf,norm_sub_sq_real]
  linarith only [h.work hc hi hf hab]

end NavierStokes.Stokes.StrongSolution
