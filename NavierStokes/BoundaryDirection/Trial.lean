module

public import NavierStokes.BoundaryDirection.TrialLoad
public import NavierStokes.BoundaryDirection.TrialState
public import NavierStokes.BoundaryDirection.TrialFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unprojected momentum before the final nonlinear correction

Only the slow solution needs a global pressure. The additional pressure
is truncated to the closed oscillation interval. This avoids any gauge
condition at times when the oscillatory field vanishes. -/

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

theorem trial_two_off (ht : t ∉ Icc (a+σ/2) (a+29*h/32)) : trialTwo H t = 0 := by
  apply Lp.ext
  filter_upwards [bodySlice_ae D H.higher.continuous t,ae_restrict_mem D.isOpen.measurableSet,
    Lp.coeFn_zero (Point d) 2 D.bulk] with x hx he hz
  exact hx.trans ((H.off₂ t ht x (subset_closure he)).trans hz.symm)

variable [NeZero d] {j : ℕ} (L : LinearStep D G a h σ x v err j S T L₀)
    (W : WaveStep D J a h σ k m B δ (G.field+L.U) v err)

private theorem trial_active (hd : d = 2 ∨ d = 3)
    (ht : t ∈ Icc (a+σ/2) (a+29*h/32)) (hG : D.SmoothSolenoidal (G.slice t))
    {p q : D.Bulk ℝ} {F : D.Velocity} (hF : SelfAt D (L.u t) F)
    (hp : MomentumAt D G t (L.u t).val (L.e t) p 0)
    (hq : ⇑q =ᵐ[D.bulk] sectionAt W.P t) :
    ∃ c, SelfAt D ((L.u+trialBody W) t) c ∧ MomentumAt D G t
      ((L.u+trialBody W) t).val ((L.e+trialRate W) t) (p+q)
        (F+trialOne W t+trialTwo W t-c) := by
  let z := (L.u+trialBody W) t
  have hu := L.values t ht
  have hh : ContDiff ℝ ∞ (L.U+W.E) := L.smooth.add W.smooth
  have hz : ⇑(D.H1Embed z) =ᵐ[D.bulk] sectionAt (L.U+W.E) t := by
    unfold z
    rw [Pi.add_apply,map_add]
    filter_upwards [hu,trial_ae W t,Lp.coeFn_add (D.H1Embed (L.u t))
      (D.H1Embed (trialBody W t))] with x hx he ha
    rw [ha,Pi.add_apply,hx,he]
    rfl
  let V := bodySobolev D hh 2 t
  have hV : D.vectorSobolevEmbed 2 V = D.H1Embed z :=
    (bodySobolev_apply D hh 2 t).trans (Lp.ext ((bodySlice_ae D hh.continuous t).trans hz.symm))
  let c := Entry.advect D hd V z
  have hc : SelfAt D z c := by
    have he := Entry.advect_ae D hd V z
    rw [hV] at he
    exact he
  let ρ := F+trialOne W t+trialTwo W t-c
  have hr : ⇑ρ =ᵐ[D.bulk] fun x =>
      -counter G (trialField W) (t,x) + gradient (sectionAt W.P t) x := by
    filter_upwards [hF.representative (section_smooth L.smooth t) hu,
      hc.representative (section_smooth hh t) hz,
      W.oscillation.path_ae t (t/δ^2),bodySlice_ae D W.higher.continuous t,
      Lp.coeFn_sub (F+trialOne W t+trialTwo W t) c,Lp.coeFn_add (F+trialOne W t) (trialTwo W t),
      Lp.coeFn_add F (trialOne W t),ae_restrict_mem D.isOpen.measurableSet]
      with y h₁ h₂ h₃ h₄ hs ha hb hy
    have hi := point_expansion (A := trialField W) (U := sectionAt L.U)
      (p := sectionAt W.P) L.smooth hG (W.div t y hy) hy
    have he : W.R₁ t (t/δ^2) y + W.R₂ (t,y) =
        -counter G (trialField W) (t,y) + gradient (sectionAt W.P t) y +
        fderiv ℝ (sectionAt (L.U+W.E) t) y (sectionAt (L.U+W.E) t y) -
        fderiv ℝ (sectionAt L.U t) y (sectionAt L.U t y) :=
      (W.residual t ht y hy).symm.trans hi
    unfold ρ
    rw [hs,Pi.sub_apply,ha,Pi.add_apply,hb,Pi.add_apply,h₁,h₂,trialOne,trialTwo,h₃,h₄,
      add_assoc,he]
    abel
  have hm := hp.sum (body_momentum_pressure D G (trialField W) t
    (section_smooth W.pressure t) hq hr)
  rw [zero_add] at hm
  exact ⟨c,hc,hm⟩

theorem trial_momentum (hd : d = 2 ∨ d = 3)
    (L : LinearStep D G a h σ x v err j S T L₀)
    (W : WaveStep D J a h σ k m B δ (G.field+L.U) v err)
    (hG : ∀ t ∈ Icc a (a+h), D.SmoothSolenoidal (G.slice t)) :
    ∃ F : D.Path, TimeBound a (a+h) F (trialCost D hd * S^2) ∧
      ∃ p : ℝ → D.Bulk ℝ, MemLp p 2 (timeMeasure a (a+h)) ∧
      ∀ᵐ t ∂timeMeasure a (a+h), ∃ c, SelfAt D ((L.u+trialBody W) t) c ∧
        MomentumAt D G t ((L.u+trialBody W) t).val ((L.e+trialRate W) t)
          (p t) ((F+trialOne W+trialTwo W) t-c) := by
  obtain ⟨F,hF,hc⟩ := L.state.convection hd
  obtain ⟨p,hp,hp'⟩ := L.pressure
  obtain ⟨q,hq,hq'⟩ := pressure_path D (p := sectionAt W.P) W.pressure a (a+h)
  let I := Icc (a+σ/2) (a+29*h/32)
  refine ⟨F,hF,p+I.indicator q,hp.add (hq.indicator measurableSet_Icc.nullMeasurableSet),?_⟩
  filter_upwards [hc,hp',ae_restrict_mem measurableSet_Ioo] with t hf hm ht
  simp only [Pi.add_apply]
  by_cases hi : t ∈ I
  · rw [indicator_of_mem hi]
    exact trial_active L W hd hi (hG t (Ioo_subset_Icc_self ht)) hf hm (hq' t)
  rw [indicator_of_notMem hi,add_zero,trial_off W hi,add_zero,
    trial_rate_off W hi,add_zero,
    trialOne,W.oscillation.path_off hi,trial_two_off W hi,add_zero,add_zero]
  exact ⟨F t,hf,by rw [sub_self];exact hm⟩

end NavierStokes.Linear.Boundary
