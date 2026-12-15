module

public import NavierStokes.BoundaryDirection.TrialField
public import NavierStokes.BoundaryDirection.MixedSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrated size and wall-weighted size of the two trial forces -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong BoundaryDirection Pressure NormalWave Real

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ σ B T L₀ : ℝ}
    {k m : ℕ} {J : Set (Point d)}
    {x : D.VGraph} {U v err : SpaceTime d → Point d}
    (H : WaveStep D J a h σ k m B δ U v err)


private theorem trial_speed (hh : h ∈ Ioc 0 1) (hB : 0 ≤ B) :
    SupSize D a (a+h) (D.H1Embed ∘ trialBody H) (B/Real.sqrt δ) := by
  have hm : 0 ≤ B/Real.sqrt δ := by positivity
  refine ⟨fun _ => B/Real.sqrt δ,TimeBound.of_continuous
    (by linarith [hh.1]) (by linarith [hh.2]) hm continuousOn_const
    (fun _ _ => (Real.norm_of_nonneg hm).le),ae_of_all _ fun t => ⟨hm,?_⟩⟩
  have he : ⇑(D.H1Embed (trialBody H t)) =ᵐ[D.bulk] sectionAt H.E t :=
    (Remainder.bodyJet_rep D (trialField H) t).2.1
  filter_upwards [he,ae_restrict_mem D.isOpen.measurableSet] with x hx hm
  rw [Function.comp_apply,hx,div_eq_mul_inv]
  exact H.speed t x hm

private theorem trial_weight [NeZero d] {A : ℝ} (hA : 0 < A) (hH : D.Hardy A)
    (hh : h ∈ Ioc 0 1) (hB : 0 ≤ B) (hd : 0 ≤ δ) :
    DualSize D a (a+h) (trialOne H) (B*δ*A) := by
  let F : NavierStokes.Force d := fun z => H.R₁ z.1 (z.1/δ^2) z.2
  have hc : Continuous F := H.oscillation.smooth.continuous.comp
    (continuous_fst.prodMk ((continuous_fst.div_const _).prodMk continuous_snd))
  have he : trialOne H = bodySlice D hc := by
    funext t
    exact Lp.ext ((H.oscillation.path_ae t (t/δ^2)).trans (bodySlice_ae D hc t).symm)
  rw [he]
  exact DualSize.weighted hA hH (by linarith [hh.1]) (by linarith [hh.2]) (by positivity)
    hc H.weighted₁

private theorem trial_time (hh : h ∈ Ioc 0 1) (hB : 0 ≤ B) (hd : δ ∈ Ioc 0 1)
    (hsmall : B ≤ δ^2*Real.sqrt δ) :
    TimeBound a (a+h) (trialOne H+trialTwo H) (B+B) := by
  have hc : Continuous (trialOne H) :=
    H.oscillation.path_smooth.continuous.comp (continuous_id.prodMk (continuous_id.div_const _))
  have hab : a ≤ a+h := by linarith [hh.1]
  have hl : a+h-a ≤ 1 := by linarith [hh.2]
  refine (TimeBound.of_continuous hab hl hB hc.continuousOn
    (fun t ht => (H.oscillation.path_bound ht (t/δ^2)).base)).add
      (TimeBound.of_continuous hab hl hB (bodySlice_continuous D H.higher.continuous).continuousOn ?_)
  intro t ht
  rw [trialTwo,bodySlice,Lp.norm_toLp]
  refine (H.norm₂ t ht).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.sqrt_pos.mpr hd.1),sq]
  exact mul_le_mul_of_nonneg_left (hsmall.trans (mul_le_of_le_one_left
    (Real.sqrt_nonneg _) (pow_le_one₀ hd.1.le hd.2))) hB

theorem trial_size (D : Domain d) [NeZero d] :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ {K a h σ k m B δ U G err} (H : WaveStep D K a h σ k m B δ U G err),
    h ∈ Ioc 0 1 → 0 ≤ B → δ ∈ Ioc 0 1 → B ≤ δ^2*Real.sqrt δ →
    TimeBound a (a+h) (trialOne H+trialTwo H) (J*B) ∧
    DualSize D a (a+h) (trialOne H+trialTwo H) (J*B*δ) ∧
    DualSize D a (a+h) (trialTwo H) (J*B^2*Real.sqrt δ) ∧
    SupSize D a (a+h) (D.H1Embed ∘ trialBody H) (J*B/Real.sqrt δ) := by
  obtain ⟨A,hA,hH⟩ := D.hardy_exists
  let J := 2+2*A
  have hj : 1 ≤ J := by unfold J; linarith
  refine ⟨J,hj,?_⟩
  intro K a h σ k m B δ U G err H hh hB hd hsmall
  have ht := hd.1
  have hw := trial_weight H hA hH hh hB ht.le
  have hv : DualSize D a (a+h) (trialTwo H) (B^2*Real.sqrt δ*A) :=
    DualSize.weighted hA hH (by linarith [hh.1]) (by linarith [hh.2]) (by positivity)
      H.higher.continuous H.weighted₂
  refine ⟨(trial_time H hh hB hd hsmall).mono ?_,(hw.add hv).mono ?_,hv.mono ?_,
    (trial_speed H hh hB).mono ?_⟩
  · rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by unfold J; linarith) hB
  · have hs : B*Real.sqrt δ ≤ δ := calc
      _ ≤ δ^2*Real.sqrt δ*Real.sqrt δ := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _)
      _ = δ^2*δ := by rw [mul_assoc,Real.mul_self_sqrt ht.le]
      _ ≤ δ := mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le hd.2)
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hB) hA.le
    unfold J
    linarith only [hx,mul_nonneg hB ht.le]
  · rw [mul_comm _ A,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold J; linarith) (sq_nonneg _)) (Real.sqrt_nonneg _)
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hB hj) (Real.sqrt_nonneg _)

end NavierStokes.Linear.Boundary
