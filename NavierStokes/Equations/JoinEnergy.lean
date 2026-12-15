module

public import NavierStokes.Equations.JoinPath
import Mathlib.Tactic.Linarith

/-!
# Energy inequalities across one join

Both dissipation and work split over half-open intervals. At the common
time the two kinetic energies agree. This also gives the inequality for
almost every starting time on the full interval.
-/

@[expose] public section

namespace NavierStokes

noncomputable section

open Set MeasureTheory

variable {a b c s t : ℝ} {p q : ℝ → ℝ}

theorem joinIntegral_left (ht : t ≤ c) :
    (∫ r in Ioc s t, joinPath c p q r) = ∫ r in Ioc s t, p r :=
  setIntegral_congr_fun measurableSet_Ioc fun _ hr => joinPath_left (hr.2.trans ht)

theorem joinIntegral_right (hs : c ≤ s) :
    (∫ r in Ioc s t, joinPath c p q r) = ∫ r in Ioc s t, q r :=
  setIntegral_congr_fun measurableSet_Ioc fun _ hr => joinPath_right (lt_of_le_of_lt hs hr.1)

theorem joinIntegral_split (hac : a ≤ c) (hct : c ≤ t) (htb : t ≤ b)
    (hp : Integrable p (timeMeasure a c)) (hq : Integrable q (timeMeasure c b)) :
    (∫ r in Ioc a t, joinPath c p q r) =
      (∫ r in Ioc a c, p r) + ∫ r in Ioc c t, q r := by
  have hi := (integrableOn_Ioc_iff_integrableOn_Ioo (f := p)).mpr hp
  have hj := (integrableOn_Ioc_iff_integrableOn_Ioo (f := q)).mpr hq
  have hl : IntegrableOn (joinPath c p q) (Ioc a c) :=
    hi.congr_fun (fun _ hr => (joinPath_left hr.2).symm) measurableSet_Ioc
  have hr : IntegrableOn (joinPath c p q) (Ioc c t) :=
    (hj.mono_set (Ioc_subset_Ioc_right htb)).congr_fun
      (fun _ hr => (joinPath_right hr.1).symm) measurableSet_Ioc
  rw [← Ioc_union_Ioc_eq_Ioc hac hct, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hl hr, joinIntegral_left le_rfl, joinIntegral_right le_rfl]

theorem joinPath_sq {E : Type*} [Norm E] (c : ℝ) (g h : ℝ → E) :
    (fun t => ‖joinPath c g h t‖^2) = joinPath c (fun t => ‖g t‖^2) (fun t => ‖h t‖^2) := by
  funext t
  unfold joinPath
  split <;> rfl

namespace Domain

variable {d : ℕ} {D : Domain d} {u v : D.Path} {f : Force d}
  {g h : ℝ → D.Derivs (Point d)}

theorem power_join (c : ℝ) (u v : D.Path) (f : Force d) :
    D.power (joinPath c u v) f = joinPath c (D.power u f) (D.power v f) := by
  funext t
  by_cases ht : t ≤ c
  · rw [joinPath_left ht]
    simp only [power, joinPath_left ht]
  · rw [joinPath_right (lt_of_not_ge ht)]
    simp only [power, joinPath_right (lt_of_not_ge ht)]

theorem EnergyFrom.after_join (hv : D.EnergyFrom v h f s b) (hs : c ≤ s) (he : u c = v c) :
    D.EnergyFrom (joinPath c u v) (joinPath c g h) f s b := by
  intro t ht
  rw [joinPath_right_eq he (hs.trans ht.1), joinPath_right_eq he hs, joinPath_sq, power_join,
    joinIntegral_right hs, joinIntegral_right hs]
  exact hv t ht

theorem EnergyFrom.join (hu : D.EnergyFrom u g f a c) (hv : D.EnergyFrom v h f c b)
    (hac : a ≤ c) (he : u c = v c)
    (hg : Integrable (fun r => ‖g r‖^2) (timeMeasure a c))
    (hh : Integrable (fun r => ‖h r‖^2) (timeMeasure c b))
    (hpu : Integrable (D.power u f) (timeMeasure a c))
    (hpv : Integrable (D.power v f) (timeMeasure c b)) :
    D.EnergyFrom (joinPath c u v) (joinPath c g h) f a b := by
  intro t ht
  rw [joinPath_left hac, joinPath_sq, power_join]
  rcases le_total t c with htc | hct
  · rw [joinPath_left htc, joinIntegral_left htc, joinIntegral_left htc]
    exact hu t ⟨ht.1, htc⟩
  · rw [joinPath_right_eq he hct, joinIntegral_split hac hct ht.2 hg hh,
      joinIntegral_split hac hct ht.2 hpu hpv]
    have h₁ := hu c ⟨hac, le_rfl⟩
    rw [he] at h₁
    linarith only [h₁, hv t ⟨hct, ht.2⟩]

theorem energy_join_ae
    (hu : ∀ᵐ s ∂timeMeasure a c, D.EnergyFrom u g f s c)
    (hv : D.EnergyFrom v h f c b) (hv' : ∀ᵐ s ∂timeMeasure c b, D.EnergyFrom v h f s b)
    (hac : a ≤ c) (hcb : c ≤ b) (he : u c = v c)
    (hg : Integrable (fun r => ‖g r‖^2) (timeMeasure a c))
    (hh : Integrable (fun r => ‖h r‖^2) (timeMeasure c b))
    (hpu : Integrable (D.power u f) (timeMeasure a c))
    (hpv : Integrable (D.power v f) (timeMeasure c b)) :
    ∀ᵐ s ∂timeMeasure a b, D.EnergyFrom (joinPath c u v) (joinPath c g h) f s b := by
  apply ae_join hac hcb
  · filter_upwards [hu, ae_restrict_mem measurableSet_Ioo] with s hs ht
    have hm : timeMeasure s c ≤ timeMeasure a c :=
      Measure.restrict_mono_set _ (Ioo_subset_Ioo_left ht.1.le)
    exact hs.join hv ht.2.le he (hg.mono_measure hm) hh (hpu.mono_measure hm) hpv
  · filter_upwards [hv', ae_restrict_mem measurableSet_Ioo] with s hs ht
    exact hs.after_join ht.1.le he

end Domain
end
end NavierStokes
