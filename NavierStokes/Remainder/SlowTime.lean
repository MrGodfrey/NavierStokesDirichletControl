module

public import NavierStokes.Remainder.SlowRescale
import Mathlib.Tactic.Linarith

/-! # Interior time regularity of the perturbed strong evolution -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Remainder.Evolution

open Strong

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b T t : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {f d g : ℝ → H} {w : ℝ → V}
    (hc : IsCompactOperator i) (hi : Function.Injective i) (hn : Relative i N)
    (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f)

include hc hi hn hB hf

private theorem unscale (hw : Evolution i N B a T x f w d g)
    (ht : t ∈ Ioo a b) (hb : b < T) (A : LinearFlow i a b)
    {φ : ℝ → Data V H a b} (hφ : ContDiffAt ℝ ∞ φ 1)
    (hh : ∀ᶠ c in 𝓝 (1 : ℝ), Scaled A N B x f c (φ c)) : ContDiffAt ℝ ∞ w t := by
  let p := fun s : ℝ => (s-a) / (t-a)
  have hp : ContDiff ℝ ∞ p := (contDiff_id.sub contDiff_const).div_const _
  have hpt : p t = 1 := div_self (sub_pos.mpr ht.1).ne'
  have hp' : Tendsto p (𝓝 t) (𝓝 1) := hpt ▸ hp.continuous.tendsto t
  have hnear : ∀ᶠ c in 𝓝 (1 : ℝ), dilate a c b < T := by
    have h : Continuous (fun c => dilate a c b) := by unfold dilate; fun_prop
    exact (h.tendsto 1).eventually (gt_mem_nhds (by simpa))
  let E : Data V H a b →L[ℝ] V :=
    (ContinuousMap.evalCLM ℝ (⟨t,Ioo_subset_Icc_self ht⟩ : Icc a b)).comp A.state
  have hcomp : ContDiffAt ℝ ∞ (fun s => E (φ (p s))) t :=
    E.contDiff.contDiffAt.comp t ((show ContDiffAt ℝ ∞ φ (p t) by rw [hpt]; exact hφ).comp t
      hp.contDiffAt)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2,hp'.eventually (lt_mem_nhds zero_lt_one),
    hp'.eventually hnear,hp'.eventually hh] with s hm hpos hq hsc
  have hst : dilate a (p s) t = s := by
    have hm' : p s * (t-a) = s-a := div_mul_cancel₀ _ (sub_pos.mpr ht.1).ne'
    unfold dilate
    linarith only [hm']
  have hq' : s ≤ dilate a (p s) b :=
    hst.ge.trans ((dilate_mono a hpos).monotone ht.2.le)
  have hsub := hw.restrict le_rfl (hm.1.trans hq') hq.le
  rw [hw.initial] at hsub
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn : ContinuousOn f (Icc a (dilate a (p s) b)))
  have hmem : MemLp f 2 (timeMeasure a (dilate a (p s) b)) :=
    MemLp.of_bound hf.continuous.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hM t (Ioo_subset_Icc_self ht))
  have he := (hsub.unique hc hi (hsc.evolution hpos) hn hB.continuous.continuousOn hmem)
    (show s ∈ Icc a (dilate a (p s) b) from ⟨hm.1,hq'⟩)
  have hts : dilate a (p s)⁻¹ s = t := by
    simpa only [hst] using dilate_cancel a t hpos
  dsimp only at he
  rw [hts] at he
  exact he.trans (path_apply A.ordered _ (Ioo_subset_Icc_self ht))

theorem time_smooth (hw : Evolution i N B a b x f w d g) :
    ContDiffOn ℝ ∞ w (Ioo a b) := by
  obtain ⟨r,hr,hw'⟩ := hw.datum_radius
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB.continuous.continuousOn : ContinuousOn B (Icc a b))
  obtain ⟨δ,hδ,hd⟩ := small_interval hn hr |M|
  intro t ht
  let s := max a (t-δ/3)
  let q := min ((t+b)/2) (t+δ/3)
  have hs : a ≤ s := le_max_left ..
  have hq : q < b := lt_of_le_of_lt (min_le_left ..) (by linarith only [ht.2])
  have ht' : t ∈ Ioo s q := ⟨max_lt ht.1 (by linarith),lt_min (by linarith only [ht.2])
    (by linarith)⟩
  have hlen : q-s < δ := by
    linarith only [show t-δ/3 ≤ s from le_max_right ..,show q ≤ t+δ/3 from min_le_right ..,hδ]
  have hsq := (ht'.1.trans ht'.2).le
  let A := linearFlow hc hi hsq
  obtain ⟨R⟩ := response_exists A N
  let P := coefficient (hB.continuous.continuousOn : ContinuousOn B (Icc s q))
  have hP : ‖P‖ ≤ |M| := (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun t =>
    (hM _ (Icc_subset_Icc hs hq.le t.property)).trans (le_abs_self _)
  obtain ⟨φ,hφ,he⟩ := (hw.restrict hs hsq hq.le).time_family hc hi R hB hf (hd R P hP hlen)
    ((hw' hs hsq hq.le).trans (by linarith only [hr]))
  exact (unscale hc hi hn hB hf (hw.restrict hs (hsq.trans hq.le) le_rfl) ht' hq A hφ he).contDiffWithinAt

end NavierStokes.Remainder.Evolution
