module

public import NavierStokes.Layers.QuantRadial
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


variable {f : Profile}

theorem running_strong_bound (hf : Cell f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry →
      0 ≤ B → OnClosure D 2 A.uncurry B → (∀ t x, x ∉ T.core → A t x = 0) →
      ∀ δ ∈ Ioc (0:ℝ) 1, ∀ t, ∀ x ∈ D.carrier,
        JetBound 2 (T.running δ A f t) x (C*B*δ⁻¹^2) ∧
        ‖deriv (fun r => T.running δ A f r x) t‖ ≤ C*B*δ⁻¹^2 := by
  obtain ⟨K,hK,hk⟩ := T.depth_pulse_bound hf
  obtain ⟨P,hP,hp⟩ := uniformCell hf
  obtain ⟨H,hH,hh⟩ := uniformCell hf.angular
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := Point d)
  let C := ‖L‖ * (2^2 * K)
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (by positivity)
  refine ⟨C+(H+P),by positivity,?_⟩
  rintro A B ha hB hb ho δ ⟨hδ,hδ'⟩ t x hx
  have hm {r : ℝ} (hr : r ≤ C + (H+P)) : r*B*δ⁻¹^2 ≤ (C+(H+P))*B*δ⁻¹^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hB) (sq_nonneg _)
  by_cases hc : x ∈ T.core
  · have hj := hb (t,x) (subset_closure hx)
    have h₀ := T.core_subset hc
    constructor
    · have hs : ContDiffOn ℝ ∞ (fun y => f (T.depth y / δ) (t/δ^2)) T.tube :=
        fun y hy => ((hf.radial _).contDiffAt.comp y
          ((T.depth_smooth hy).div_const δ)).contDiffWithinAt
      apply ((hk hδ hδ' (t/δ^2) x hc hx).bilinear (flow_space_jet ha hj) hs
        (flow_slice ha t).contDiffOn T.isOpen_tube h₀ L).mono
      apply le_trans _ (hm (r := C) (by linarith))
      unfold C
      exact le_of_eq (by ring)
    have ht : HasDerivAt (fun s => A s x) (fderiv ℝ A.uncurry (t,x) (1,0)) t :=
      ((ha.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt
        (f := fun r => (r,x)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
    have h₁ : ‖deriv (fun r => A r x) t‖ ≤ B := by
      rw [ht.deriv]
      exact (jet_part ha.contDiffAt (v := (1,0)) (by simp [Prod.norm_def]) hj).base
    have hz := div_nonneg (T.depth_pos h₀ hx).le hδ.le
    unfold running
    rw [(T.pulse_time (A := A) ht.differentiableAt hf δ).deriv]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,norm_mul,Real.norm_of_nonneg (sq_nonneg δ⁻¹)]
    apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (hh _ hz (t/δ^2))
      (sq_nonneg _)) hj.base (norm_nonneg _) (mul_nonneg hH (sq_nonneg _)))
      (mul_le_mul (hp _ hz (t/δ^2)) h₁ (norm_nonneg _) hP)).trans
    apply le_trans _ (hm (r := H+P) (by linarith))
    rw [add_mul,add_mul,mul_right_comm H]
    exact add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg hP hB)
      (one_le_pow₀ ((one_le_inv₀ hδ).mpr hδ')))
  · have he : T.running δ A f t =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [T.core_compact.isClosed.isOpen_compl.eventually_mem hc] with y hy
      simp [running,pulse,ho t y hy]
    refine ⟨((jet_zero 2 x).mono (by positivity)).congr he.symm,?_⟩
    have he' : (fun r => T.running δ A f r x) = fun _ => 0 :=
      funext fun r => by simp [running,pulse,ho r x hc]
    rw [he',deriv_const',norm_zero]
    positivity

end NavierStokes.Domain.TubeWidth
