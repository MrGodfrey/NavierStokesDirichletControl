module

public import NavierStokes.Linear.Family
import Mathlib.Tactic.Linarith

/-!
# Returning from the dilated clock to the original equation
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Strong Stokes

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {a b T c : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {A : LinearFlow i a b} {y : Data V H a b}

variable [CompleteSpace V] [CompleteSpace H]

theorem Scaled.solution (h : Scaled A B x c y) (hc : 0 < c) :
    Solution i B a (dilate a c b) x 0
      (fun t => A.velocity y (dilate a c⁻¹ t))
      (fun t => c⁻¹ • A.rate y (dilate a c⁻¹ t)) := by
  have hy := A.solution y
  refine ⟨?_,((A.continuous y).comp (dilate_continuous _ _)).continuousOn,
    dilate_memLp hc (Lp.memLp _),?_,?_⟩
  · rw [dilate_start]
    exact hy.initial.trans h.initial
  · intro t ht
    rw [dilate_integral hc ht.1,← h.initial]
    exact hy.primitive _ (dilate_maps a b hc ht)
  · filter_upwards [dilate_ae hc (A.adjoint y),dilate_ae hc h.load] with t ht he z
    have heq : dilate a c (dilate a c⁻¹ t) = t := by
      simpa only [inv_inv] using dilate_cancel a t (inv_pos.mpr hc)
    rw [heq] at he
    rw [rhs,Pi.zero_apply,zero_add,← he,inner_add_right,← ht,
      ContinuousLinearMap.adjoint_inner_right,add_comm]


theorem Solution.time_smooth (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hB : ContDiff ℝ ∞ B) {w : ℝ → V} {d : ℝ → H}
    (hw : Solution i B a T x 0 w d) : ContDiffOn ℝ ∞ w (Ioo a T) := by
  intro t ht
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  let A := linearFlow hc hi (ht.1.trans htb).le
  obtain ⟨φ,hφ,hh⟩ := time_family A hc hi hB x
  let p := fun s : ℝ => (s-a) / (t-a)
  have hp : ContDiff ℝ ∞ p := (contDiff_id.sub contDiff_const).div_const _
  have hpt : p t = 1 := div_self (sub_pos.mpr ht.1).ne'
  have hp' : Tendsto p (𝓝 t) (𝓝 1) := hpt ▸ hp.continuous.tendsto t
  have hnear : ∀ᶠ c in 𝓝 (1 : ℝ), dilate a c b < T := by
    have h : Continuous (fun c => dilate a c b) := by unfold dilate; fun_prop
    exact (h.tendsto 1).eventually (gt_mem_nhds (by simpa))
  let E : Data V H a b →L[ℝ] V :=
    (ContinuousMap.evalCLM ℝ (⟨t,ht.1.le,htb.le⟩ : Icc a b)).comp A.state
  have hcomp : ContDiffAt ℝ ∞ (fun s => E (φ (p s))) t :=
    E.contDiff.contDiffAt.comp t ((show ContDiffAt ℝ ∞ φ (p t) by rw [hpt]; exact hφ).comp t
      hp.contDiffAt)
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Icc_mem_nhds ht.1 ht.2,hp'.eventually (lt_mem_nhds zero_lt_one),
    hp'.eventually hnear,hp'.eventually hh] with s hm hpos hq hsc
  have hst : dilate a (p s) t = s := by
    have hm' : p s * (t-a) = s-a := div_mul_cancel₀ _ (sub_pos.mpr ht.1).ne'
    unfold dilate
    linarith only [hm']
  have hq' : s ≤ dilate a (p s) b :=
    hst.ge.trans ((dilate_mono a hpos).monotone htb.le)
  have hab := hm.1.trans hq'
  have hw' := hw.strong.restrict le_rfl hab hq.le
  rw [hw.strong.initial] at hw'
  have hu : Solution i B a (dilate a (p s) b) x 0 w d := hw'
  have he := (hu.unique hc hi hB.continuous.continuousOn (MemLp.zero ..)
    (hsc.solution hpos) hab).1 (show s ∈ Icc a (dilate a (p s) b) from ⟨hm.1,hq'⟩)
  have hts : dilate a (p s)⁻¹ s = t := by
    simpa only [hst] using dilate_cancel a t hpos
  dsimp only at he
  rw [hts] at he
  exact he.trans (path_apply A.ordered _ (show t ∈ Icc a b from ⟨ht.1.le,htb.le⟩))

end NavierStokes.Linear
