module

public import NavierStokes.Spaces.Translation

/-!
# Translated local integrals as probes of compactness

At fixed radius each probe is a bounded operator on L². Its dependence
on the center is controlled by the translation estimate of the field.
-/

@[expose] public section

open Set MeasureTheory Metric
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrate on a finite-measure set using the L² pairing with its indicator. -/
def setProbe {s : Set (Point d)} (hs : MeasurableSet s) (hm : volume s ≠ ⊤) :
    Ambient d E →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).lpPairing volume 2 2 (indicatorConstLp 2 hs hm 1)

theorem setProbe_apply {s : Set (Point d)} (hs : MeasurableSet s) (hm : volume s ≠ ⊤)
    (u : Ambient d E) : setProbe hs hm u = ∫ x in s, u x := by
  rw [setProbe, ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm) (c := (1 : ℝ))] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

theorem bulk_volume_ne_top : volume D.carrier ≠ ⊤ :=
  (measure_mono subset_closure).trans_lt D.compact_closure.measure_lt_top |>.ne

/-- Constant for the finite-volume L² to L¹ estimate. -/
def bulkProbeNorm : ℝ := ‖setProbe (E := ℝ) D.isOpen.measurableSet D.bulk_volume_ne_top‖

theorem bulkProbeNorm_nonneg : 0 ≤ D.bulkProbeNorm := norm_nonneg _

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem bulk_norm_integral_le {u : D.Bulk E} {f : Point d → E} (hu : ⇑u =ᵐ[D.bulk] f) :
    (∫ x in D.carrier, ‖f x‖) ≤ D.bulkProbeNorm * ‖u‖ := by
  let v := (Lp.memLp u).norm.toLp _
  have hv : ‖v‖ = ‖u‖ := by
    rw [show v = (Lp.memLp u).norm.toLp _ from rfl, Lp.norm_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def]
  have he : ⇑(D.zeroExtend v) =ᵐ[D.bulk] (fun x => ‖f x‖) :=
    (D.zeroExtend_ae v).restrict.trans
      ((indicator_ae_eq_restrict D.isOpen.measurableSet.nullMeasurableSet).trans
        ((Lp.memLp u).norm.coeFn_toLp.trans (hu.fun_comp norm)))
  let B := setProbe (E := ℝ) D.isOpen.measurableSet D.bulk_volume_ne_top
  calc
    _ = B (D.zeroExtend v) := by rw [show B = _ from rfl, setProbe_apply]; exact integral_congr_ae he.symm
    _ ≤ ‖B (D.zeroExtend v)‖ := Real.le_norm_self _
    _ ≤ ‖B‖ * ‖D.zeroExtend v‖ := B.le_opNorm _
    _ = _ := by rw [LinearIsometry.norm_map, hv]; rfl

omit [CompleteSpace E] in
theorem shift_shift (u : Ambient d E) (x y : Point d) :
    shift x (shift y u) = shift (x + y) u := by
  apply Lp.ext
  refine (shift_ae_eq x (shift_ae y u)).trans ?_
  simpa only [add_assoc] using (shift_ae (x + y) u).symm

/-- Unnormalized local integral at a center. -/
def ballProbe (r : ℝ) (x : Point d) : D.Bulk E →L[ℝ] E :=
  setProbe (s := ball (0 : Point d) r) measurableSet_ball measure_ball_lt_top.ne ∘L
    (shift x).toContinuousLinearMap ∘L D.zeroExtend.toContinuousLinearMap

def ballProbeNorm (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (r : ℝ) : ℝ :=
  ‖setProbe (E := E) (s := ball (0 : Point d) r) measurableSet_ball measure_ball_lt_top.ne‖

theorem ballProbeNorm_nonneg (r : ℝ) : 0 ≤ ballProbeNorm d E r := norm_nonneg _

theorem ballProbe_norm_le (r : ℝ) (x : Point d) (u : D.Bulk E) :
    ‖D.ballProbe r x u‖ ≤ ballProbeNorm d E r * ‖u‖ := by
  have h := (setProbe (s := ball (0 : Point d) r) measurableSet_ball
    measure_ball_lt_top.ne).le_opNorm (shift x (D.zeroExtend u))
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map] at h
  exact h

theorem ballProbe_integral {u : D.Bulk E} {f : Point d → E} (hu : ⇑(D.zeroExtend u) =ᵐ[volume] f)
    (r : ℝ) (x : Point d) : D.ballProbe r x u = ∫ h in ball (0 : Point d) r, f (x + h) := by
  change setProbe (s := ball (0 : Point d) r) measurableSet_ball measure_ball_lt_top.ne (shift x (D.zeroExtend u)) = _
  rw [setProbe_apply]
  apply integral_congr_ae
  filter_upwards [(shift_ae_eq x hu).restrict] with h hh
  rw [hh, add_comm]

theorem ballProbe_dist_le (r : ℝ) (x y : Point d) {z : D.Jet (Point d)}
    (hz : z ∈ closure (D.compactJets (Point d))) :
    dist (D.ballProbe r x z.fst) (D.ballProbe r y z.fst) ≤
      ballProbeNorm d (Point d) r * (dist x y * ‖z.snd‖) := by
  let B := setProbe (E := Point d) (s := ball (0 : Point d) r) measurableSet_ball measure_ball_lt_top.ne
  let u := D.zeroExtend z.fst
  change dist (B (shift x u)) (B (shift y u)) ≤ ‖B‖ * _
  refine (B.dist_le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have he : shift y (shift (x-y) u) = shift x u := by rw [shift_shift, add_sub_cancel]
  rw [← he, dist_eq_norm, ← map_sub, LinearIsometry.norm_map, dist_eq_norm]
  exact D.translation_closure hz (x-y)

end NavierStokes.Domain
