module

public import NavierStokes.BoundaryDirection.TrialField
public import NavierStokes.BoundaryDirection.LinearEvolution
public import NavierStokes.Potential.MotionLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strong norms, solenoidality and wall trace of the fast velocity. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}
open BoundaryDirection Pressure NormalWave
open Remainder (bodyJet bodyJet_fst bodyJet_rep)

variable {σ B T L₀ : ℝ} {k m : ℕ} {J : Set (Point d)}
    {x : D.VGraph} {U v err : SpaceTime d → Point d}
    (H : WaveStep D J a h σ k m B δ U v err)

theorem trial_ae (t : ℝ) : ⇑(D.H1Embed (trialBody H t)) =ᵐ[D.bulk] sectionAt H.E t :=
  (bodyJet_rep D (trialField H) t).2.1

theorem trial_off (ht : t ∉ Icc (a+σ/2) (a+29*h/32)) : trialBody H t = 0 := by
  apply D.H1Embed_injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [trial_ae H t,ae_restrict_mem D.isOpen.measurableSet,
    Lp.coeFn_zero (Point d) 2 D.bulk] with x hx he hz
  exact hx.trans ((H.off t ht x (subset_closure he)).trans hz.symm)

theorem trial_rate_off (ht : t ∉ Icc (a+σ/2) (a+29*h/32)) : trialRate H t = 0 := by
  have he : (D.H1Embed ∘ trialBody H) =ᶠ[𝓝 t] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
    rw [Function.comp_apply,trial_off H hs,map_zero,Pi.zero_apply]
  have hd := Remainder.body_derivative D (trialField H) t
  rw [← body_value] at hd
  exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem trial_div [NeZero d] (t : ℝ) : D.DivFree (D.H1Embed (trialBody H t)) :=
  Remainder.divFree_smooth (SmoothSolenoidal.of_piola
    ((trialField H).slice_smooth t).contDiffOn (H.div t)) (trial_ae H t)

theorem trial_trace [NeZero d] {j : ℕ} (L : LinearStep D G a h σ x v err j S T L₀)
    (H : WaveStep D J a h σ k m B δ U v err) (t : ℝ) :
    ∃ z : D.Wall (Point d), D.HasTrace (D.H1Embed ((L.u + trialBody H) t)) z ∧
      ⇑z =ᵐ[D.surface] fun y => H.g (t,y) • D.normal y := by
  obtain ⟨z,hz,he⟩ := L.trace t
  obtain ⟨y,hy,hf⟩ := trace_of_closed_smooth ((trialField H).slice_smooth t).contDiffOn
    (trial_ae H t).symm
  rw [Pi.add_apply,map_add]
  refine ⟨_,hz.add hy,?_⟩
  filter_upwards [he,hf,D.ae_boundary,Lp.coeFn_add z y] with w hw hv hD hsum
  rw [hsum,Pi.add_apply,hw,hv]
  exact H.wall t w hD

theorem trial_state (hh : h ∈ Ioc 0 1) (hB : 0 ≤ B) :
    StrongState D a (a+h) (trialBody H) (trialRate H)
      (bodyCost D * (B*(Real.sqrt δ)⁻¹*δ⁻¹^2)) := by
  let R := B*(Real.sqrt δ)⁻¹*δ⁻¹^2
  have hR : 0 ≤ R := by unfold R; positivity
  have hab : a ≤ a+h := le_add_of_nonneg_right hh.1.le
  have hlen : a+h-a ≤ 1 := by rw [add_sub_cancel_left]; exact hh.2
  have hn : 0 ≤ bodyCost D * R := mul_nonneg (bodyCost_nonneg D) hR
  have hl (s : ℝ) (hs : s ≤ ‖D.vectorSobolevJet 0‖ + ‖D.vectorSobolevEmbed 0‖ + 1) :
      s * (R * ‖D.scalarOne‖) ≤ bodyCost D * R := by
    unfold bodyCost
    rw [← mul_assoc s R ‖D.scalarOne‖,mul_right_comm _ ‖D.scalarOne‖ R]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hR) (norm_nonneg D.scalarOne)
  let A := trialField H
  refine ⟨(Remainder.bodyJet_continuous D A).continuousOn,?_,?_,?_,?_,
    bodySobolev D A.smooth 2,?_,ae_of_all _ (fun t =>
      (bodySobolev_apply D A.smooth 2 t).trans (bodyJet_fst D A t).symm)⟩
  · intro t _
    apply ((D.vectorSobolevJet 0).le_opNorm (bodySobolev D A.smooth 1 t)).trans
    exact (mul_le_mul_of_nonneg_left (bodySlice_bound D A.smooth 1 t hR
      (fun j hj x hx => H.space t x hx j (hj.trans (by decide))))
        (norm_nonneg (D.vectorSobolevJet 0))).trans
      (hl _ (by linarith [norm_nonneg (D.vectorSobolevEmbed 0)]))
  · unfold trialBody
    rw [body_value]
    exact ((body_force_smooth D A.smooth).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  · unfold trialBody
    rw [body_value]
    exact ae_of_all _ (Remainder.body_derivative D A)
  · apply TimeBound.of_continuous hab hlen hn
      (bodySlice_continuous D (timePartial_smooth A.smooth).continuous).continuousOn
    intro t _
    apply (body_time_bound D (timePartial_smooth A.smooth) (j:=0) (t:=t) hR ?_).base.trans
      (hl _ (by linarith [norm_nonneg (D.vectorSobolevJet 0)]))
    intro x hx
    apply JetBound.zero
    rw [Remainder.time_rate A t x]
    exact H.time t x hx
  apply TimeBound.of_continuous hab hlen hn (bodySobolev_smooth D A.smooth 2).continuous.continuousOn
  intro t _
  have h₂ := bodySlice_bound D A.smooth 2 t hR (fun j hj x hx => H.space t x hx j hj)
  refine h₂.trans ?_
  simpa only [one_mul] using hl 1 (by linarith [norm_nonneg (D.vectorSobolevJet 0),norm_nonneg (D.vectorSobolevEmbed 0)])

end NavierStokes.Linear.Boundary
