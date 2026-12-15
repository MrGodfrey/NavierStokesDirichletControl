module

public import NavierStokes.Iteration.NormalPieces
import Mathlib.Tactic.Linarith

/-!
# Dissipation of controlled slabs near a fixed free reference
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

namespace NavierStokes.Iteration.Schedule

variable {L : ℝ} {p C : ℕ → ℝ} (s : Schedule L p C)
  {d : ℕ} {D : Domain d} {T : ℝ} {Γ : Set (Point d)}
  {w : ℕ → D.Path} {v : D.Path} {x : ℕ → D.Velocity} {g : ℕ → ℝ → D.Wall ℝ}

/-- Only a uniform, almost everywhere H¹ bound for the difference is needed
for summability. Decay is used separately for convergence of the velocity. -/
theorem gradient_summable (hT : L ≤ T)
    (hp : ∀ j, D.NormalControlled Γ (x j) (g j) (w j) (s.time j) (s.time (j+1)))
    (hv : D.Free v 0 T) {M : ℝ}
    (hb : ∀ j, ∀ᵐ t ∂timeMeasure (s.time j) (s.time (j+1)), D.SmallH1 (w j t - v t) M) :
    Summable (fun j => ∫ t in s.cell j, ‖grad (w j) t‖^2) := by
  have ht : s.stop ≤ T := s.fits.le.trans hT
  have hG := (canonical_energy hv).1.restrict le_rfl ht
  have hi : Integrable (fun t => ‖grad v t‖^2) (timeMeasure 0 s.stop) :=
    (memLp_two_iff_integrable_sq_norm hG.2.1.aestronglyMeasurable).mp hG.2.1
  let F := fun t => 2*M^2 + 2*‖grad v t‖^2
  have hF : IntegrableOn F (Ioc 0 s.stop) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (f := F)).mpr
      ((integrable_const _).add (hi.const_mul 2))
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun j => ?_) (s.hasSum_cells hF).summable
  obtain ⟨_,hw⟩ := (hp j).spatial
  have H := time_grad hw
  have hV := hG.restrict (s.time_nonneg j) (s.time_lt (j+1)).le
  have hf : IntegrableOn F (s.cell j) := hF.mono_set
    ((s.cell_subset j).trans Ioo_subset_Ioc_self)
  rw [cell,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm
    H.2.1.aestronglyMeasurable).mp H.2.1)
    ((integrableOn_Ioc_iff_integrableOn_Ioo (f := F)).mp hf)
  filter_upwards [hb j,H.2.2,hV.2.2] with t hB hw hv
  obtain ⟨q,hq,hn⟩ := hB
  have he : grad (w j) t - grad v t = q := (hw.sub hv).unique hq
  have hN : ‖grad (w j) t - grad v t‖ < M := by
    rw [he]
    exact (WithLp.norm_snd_le D.Velocity (WithLp.toLp 2 (w j t - v t,q))).trans_lt hn
  have hle := (norm_le_norm_sub_add (grad (w j) t) (grad v t)).trans
    (add_le_add_left hN.le _)
  unfold F
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hle 2,sq_nonneg (M - ‖grad v t‖)]

end NavierStokes.Iteration.Schedule
