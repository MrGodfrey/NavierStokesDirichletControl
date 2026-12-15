module

public import NavierStokes.Spaces.BallProbe
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the L² norm from ball integrals and a gradient bound

Integrate the translation estimate paired with the original field over
the shift ball. Swapping the center and shift integrals gives exactly the
ball probes. This calculation is performed only on compact smooth jets.
A closed inequality then passes to all jets with zero Dirichlet data.
-/

@[expose] public section

open Set MeasureTheory Metric
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {r b : ℝ}

def probeWeight (r : ℝ) : ℝ :=
  D.bulkProbeNorm / volume.real (ball (0 : Point d) r)

theorem probeWeight_nonneg (r : ℝ) : 0 ≤ D.probeWeight r :=
  div_nonneg D.bulkProbeNorm_nonneg ENNReal.toReal_nonneg

private theorem inner_shift_restricted {u : D.Velocity} {f : Point d → Point d}
    (hu : ⇑(D.zeroExtend u) =ᵐ[volume] f) (hf : tsupport f ⊆ D.carrier) (h : Point d) :
    (∫ x in D.carrier, ⟪f x, f (x + h)⟫) = ⟪D.zeroExtend u, shift h (D.zeroExtend u)⟫ := by
  rw [L2.inner_def, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards [hu, shift_ae_eq h hu] with x hx hy
    rw [hx, hy]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from fun ht => hx (hf ht)),
      inner_zero_left]

private theorem probe_integral_bound {z : D.Jet (Point d)}
    (hz : z ∈ D.compactJets (Point d)) (hb : 0 ≤ b)
    (hp : ∀ x ∈ D.carrier, ‖D.ballProbe r x z.fst‖ ≤ b) :
    volume.real (ball (0 : Point d) r) * ((‖z.fst‖ - r * ‖z.snd‖) * ‖z.fst‖) ≤
      b * (D.bulkProbeNorm * ‖z.fst‖) := by
  have ht := D.translation_compactJet hz
  obtain ⟨f, hrep, hc, hs⟩ := hz
  have hu := D.zeroExtend_ae_eq hrep.2.1 (fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))
  let B := ball (0 : Point d) r
  let F := fun (x h : Point d) => ⟪f x, f (x + h)⟫
  have hf := hrep.1.continuous
  have hF : Continuous (Function.uncurry F) :=
    (hf.comp continuous_fst).inner (hf.comp (continuous_fst.add continuous_snd))
  have hi : Integrable (Function.uncurry F) (D.bulk.prod (volume.restrict B)) := by
    rw [bulk, Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact
      (D.compact_closure.prod (isCompact_closedBall 0 r))).mono_set
        (prod_mono subset_closure ball_subset_closedBall)
  have hlo (h : Point d) (hh : h ∈ B) :
      (‖z.fst‖ - r * ‖z.snd‖) * ‖z.fst‖ ≤ ∫ x in D.carrier, F x h := by
    have hh' : ‖h‖ ≤ r := (mem_ball_zero_iff.mp hh).le
    have h1 := (real_inner_le_norm (D.zeroExtend z.fst)
      (D.zeroExtend z.fst - shift h (D.zeroExtend z.fst) : Ambient d (Point d)))
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_rev, LinearIsometry.norm_map] at h1
    have h2 := (ht h).trans (mul_le_mul_of_nonneg_right hh' (norm_nonneg _))
    change _ ≤ ∫ x in D.carrier, ⟪f x, f (x + h)⟫
    rw [D.inner_shift_restricted hu hs h]
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (norm_nonneg z.fst)]
  have hhi (x : Point d) (hx : x ∈ D.carrier) :
      (∫ h in B, F x h) ≤ b * ‖f x‖ := by
    have hix : IntegrableOn (fun h => f (x + h)) B :=
      ((hf.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    change (∫ h in B, ⟪f x, f (x + h)⟫) ≤ _
    rw [integral_inner hix, ← D.ballProbe_integral hu r x, mul_comm b]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hp x hx) (norm_nonneg _))
  calc
    _ = ∫ _h in B, (‖z.fst‖ - r * ‖z.snd‖) * ‖z.fst‖ := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ h in B, ∫ x in D.carrier, F x h :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi.integral_prod_right
        measurableSet_ball hlo
    _ = ∫ x in D.carrier, ∫ h in B, F x h := (integral_integral_swap (f := F) hi).symm
    _ ≤ ∫ x in D.carrier, b * ‖f x‖ :=
      setIntegral_mono_on hi.integral_prod_left
        (((hf.integrable_of_hasCompactSupport hc).norm.const_mul b).integrableOn)
        D.isOpen.measurableSet hhi
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (D.bulk_norm_integral_le hrep.2.1) hb

theorem norm_le_probes_compact {z : D.Jet (Point d)}
    (hz : z ∈ D.compactJets (Point d)) (hr : 0 < r) (hb : 0 ≤ b)
    (hp : ∀ x ∈ D.carrier, ‖D.ballProbe r x z.fst‖ ≤ b) :
    ‖z.fst‖ ≤ r * ‖z.snd‖ + D.probeWeight r * b := by
  have hm : 0 < volume.real (ball (0 : Point d) r) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨0, mem_ball_self hr⟩).ne' measure_ball_lt_top.ne
  by_cases hzero : z.fst = 0
  · rw [hzero, norm_zero]
    exact add_nonneg (mul_nonneg hr.le (norm_nonneg _)) (mul_nonneg (D.probeWeight_nonneg _) hb)
  rw [← sub_le_iff_le_add', probeWeight, div_mul_eq_mul_div, le_div_iff₀ hm]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hzero)
  linarith only [D.probe_integral_bound hz hb hp]

theorem norm_le_probes {z : D.Jet (Point d)}
    (hz : z ∈ closure (D.compactJets (Point d))) (hr : 0 < r) (hb : 0 ≤ b)
    (hp : ∀ x ∈ D.carrier, ‖D.ballProbe r x z.fst‖ ≤ b) :
    ‖z.fst‖ ≤ r * ‖z.snd‖ + D.probeWeight r * b := by
  let C := ballProbeNorm d (Point d) r
  let B := fun y : D.Jet (Point d) => b + C * ‖y.fst - z.fst‖
  have hC : 0 ≤ C := ballProbeNorm_nonneg r
  have hineq (y : D.Jet (Point d)) (hy : y ∈ D.compactJets (Point d)) :
      ‖y.fst‖ ≤ r * ‖y.snd‖ + D.probeWeight r * B y := by
    refine D.norm_le_probes_compact hy hr (add_nonneg hb (mul_nonneg hC (norm_nonneg _))) ?_
    intro x hx
    calc
      _ = ‖D.ballProbe r x z.fst + D.ballProbe r x (y.fst - z.fst)‖ := by
        rw [map_sub, add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hp x hx) (D.ballProbe_norm_le r x _))
  have hfst := (WithLp.fstL 2 ℝ D.Velocity (D.Derivs (Point d))).continuous
  have hsnd := (WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))).continuous
  have hB : Continuous B := continuous_const.add (continuous_const.mul
    (hfst.sub continuous_const).norm)
  have hcl : IsClosed {y : D.Jet (Point d) |
      ‖y.fst‖ ≤ r * ‖y.snd‖ + D.probeWeight r * B y} :=
    isClosed_le hfst.norm ((continuous_const.mul hsnd.norm).add (continuous_const.mul hB))
  have he : ‖z.fst‖ ≤ r * ‖z.snd‖ + D.probeWeight r * B z :=
    closure_minimal (fun y => hineq y) hcl hz
  simpa only [B, sub_self, norm_zero, mul_zero, add_zero] using he

end NavierStokes.Domain
