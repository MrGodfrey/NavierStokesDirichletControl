module

public import NavierStokes.Linear.SmoothingTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth replacement of a localized null control -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

variable {n : ℕ} [NeZero n] {D : Domain n} {a b c s h σ : ℝ}
    {G : Background n} {S K : Set (Point n)} {f : ℝ → D.Velocity}


open Pressure Smoothing
set_option maxHeartbeats 600000

variable {x : D.VGraph} {M : ℝ} {w : ℝ → D.VGraph} {d : ℝ → D.Velocity}

theorem Supported.smooth_bound (hs : Supported D G S a (a+h) (a+h/3) (h/6) x f)
    (hh : h ∈ Ioc 0 1) (ht : s ∈ Icc (a+3*h/4) (a+h)) (hσ : 0 < σ) (hr : σ ≤ h/12)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.reversed D a s) a s M)
    (hw : Solution (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h)
      x (bodySlice D (field_smooth σ hs.mem).continuous) w d) :
    ‖D.massInclusion (w s)‖ ≤ (σ + Real.sqrt σ) * regularCost M (h/12) * ‖hs.mem.toLp _‖ := by
  by_cases hz : D.massInclusion (w s) = 0
  · rw [hz,norm_zero]
    unfold regularCost
    positivity
  let y := ‖D.massInclusion (w s)‖⁻¹ • w s
  have hp := norm_pos_iff.mpr hz
  have hy : ‖D.massInclusion y‖ = 1 := by
    unfold y
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have has : a ≤ s := by linarith [ht.1,hh.1]
  obtain ⟨v,p,hv⟩ := Linear.solve (i := D.massInclusion)
    D.massInclusion_compact D.massInclusion_injective hB.continuous
    (show MemLp (0 : ℝ → D.Velocity) 2 (timeMeasure a s) from MemLp.zero) has y
  obtain ⟨u,e,hu,he⟩ := hs.solve
  have hu' : u s = 0 := he ⟨by linarith [ht.1,hh.1],ht.2⟩
  have h₁ := (G.dual D a s).pairing has (hw.restrict le_rfl has ht.2) hv
  have h₂ := (G.dual D a s).pairing has (hu.restrict le_rfl has ht.2) hv
  rw [hw.strong.initial] at h₁
  rw [hu.strong.initial,hu',map_zero,inner_zero_left] at h₂
  unfold y at h₁
  rw [map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
    ← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul] at h₁
  have hb := (le_abs_self _).trans (tested hs hh ht hσ hr hB hy hv)
  linarith only [h₁,h₂,hb]

theorem Supported.smooth (hs : Supported D G S a (a+h) (a+h/3) (h/6) x f)
    (hh : h ∈ Ioc 0 1) (hσ : 0 < σ) (hr : σ ≤ h/12)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.backward D) a (a+h) M) :
    ∃ w d, Solution (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h)
      x (bodySlice D (field_smooth σ hs.mem).continuous) w d ∧
      ∀ s ∈ Icc (a+3*h/4) (a+h), ‖D.massInclusion (w s)‖ ≤
        (σ + Real.sqrt σ) * regularCost M (h/12) * ‖hs.mem.toLp _‖ := by
  have hf := (bodySlice_memLp D (field_smooth σ hs.mem).continuous a (a+h)).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  obtain ⟨w,d,hw⟩ := Linear.solve (i := D.massInclusion) D.massInclusion_compact
    D.massInclusion_injective (G.forward_smooth D).continuous.continuousOn hf
    (show a ≤ a+h by linarith [hh.1]) x
  refine ⟨w,d,hw,fun s ht => hs.smooth_bound hh ht hσ hr ?_ hw⟩
  exact ⟨(G.reversed_smooth D a s).continuous.continuousOn,fun _ hz =>
    hB.bound _ (Icc_subset_Icc le_rfl ht.2 (reflect_mem hz))⟩

end NavierStokes.Linear
