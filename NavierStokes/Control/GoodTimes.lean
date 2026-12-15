module

public import NavierStokes.Control.SingleInterval
public import NavierStokes.Energy.AlmostEverywhere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating a lower bound on good terminal times

We keep the actual time on the full ramp and hold interval. The set of
stopping times used by the switching argument is shifted back by h.
Only the holding interval contributes to the lower bound. The full
dissipation may also include the ramp.
-/

@[expose] public section

open Set MeasureTheory

namespace NavierStokes.Control

theorem goodTimeLowerBound_integral {h s : ℝ} (hh : 0 ≤ h) (hs : 0 < s)
    {Y : ℝ → ℝ} (hi : IntegrableOn Y (Ioo 0 (h+s)))
    (hY : ∀ t, 0 ≤ Y t) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo 0 (h+s)), P t) :
    GoodTimeLowerBound s (∫ r in Ioc 0 (h+s), Y r) (fun t => Y (h+t)) {t | P (h+t)} := by
  intro m _ hm
  have sub : Ioo (h+s/2) (h+s) ⊆ Ioo 0 (h+s) :=
    Ioo_subset_Ioo (by linarith) le_rfl
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo (h+s/2) (h+s)), P t :=
    ae_mono (Measure.restrict_mono_set _ sub) hP
  have hlower : (fun _ : ℝ => m) ≤ᵐ[volume.restrict (Ioo (h+s/2) (h+s))] Y := by
    filter_upwards [hgood, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have htime : h + (t - h) = t := by ring
    have hdiff : t-h ∈ Ioo (s/2) s := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have hp : P (h+(t-h)) := by rwa [htime]
    simpa only [htime] using hm (t-h) ⟨hdiff, hp⟩
  have hint : IntegrableOn (fun _ : ℝ => m) (Ioo (h+s/2) (h+s)) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have lower := setIntegral_mono_ae_restrict hint (hi.mono_set sub) hlower
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith),
    smul_eq_mul, show h+s-(h+s/2) = s/2 by ring] at lower
  rw [integral_Ioc_eq_integral_Ioo]
  exact lower.trans (setIntegral_mono_set hi (ae_of_all _ hY) (ae_of_all _ fun _ hx => sub hx))

end NavierStokes.Control
