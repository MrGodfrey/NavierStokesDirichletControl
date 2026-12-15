module

public import NavierStokes.Equations.RegularTimes

/-!
# Restricting the distributional momentum equation

Every test on a smaller cylinder is extended by zero using the canonical
continuous linear inclusion. The pressure is restricted by its transpose.
The equalities with the actual test and all its spatial and temporal
derivatives are checked on the ambient space, including the endpoints.
-/

@[expose] public section

open Set MeasureTheory
open scoped Distributions

namespace NavierStokes

variable {a b s t : ℝ}

theorem timeMeasure_mono (ha : a ≤ s) (hb : t ≤ b) :
    timeMeasure s t ≤ timeMeasure a b :=
  Measure.restrict_mono_set _ (Ioo_subset_Ioo ha hb)

namespace Domain

noncomputable section

variable {d : ℕ} (D : Domain d)

theorem cylinder_mono (ha : a ≤ s) (hb : t ≤ b) :
    D.cylinder s t ≤ D.cylinder a b :=
  prod_mono (Ioo_subset_Ioo ha hb) (Subset.rfl)

def includeTest (_ha : a ≤ s) (_hb : t ≤ b) : D.Test s t →L[ℝ] D.Test a b :=
  TestFunction.monoCLM ℝ

def restrictPressure (ha : a ≤ s) (hb : t ≤ b) : D.Pressure a b →L[ℝ] D.Pressure s t :=
  (D.includeTest ha hb).precompCompactConvergenceCLM ℝ

theorem restrictPressure_apply (ha : a ≤ s) (hb : t ≤ b) (p : D.Pressure a b)
    (φ : D.Test s t) : D.restrictPressure ha hb p φ = p (D.includeTest ha hb φ) := rfl

theorem includeTest_coe (ha : a ≤ s) (hb : t ≤ b) (φ : D.Test s t) :
    ⇑(D.includeTest ha hb φ) = ⇑φ := by
  rw [includeTest, TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl, D.cylinder_mono ha hb⟩]

theorem includeTest_dx (ha : a ≤ s) (hb : t ≤ b) (i : Fin d) (φ : D.Test s t) :
    D.includeTest ha hb (dx i φ) = dx i (D.includeTest ha hb φ) := by
  apply TestFunction.ext
  intro y
  rw [D.includeTest_coe, dx, dx, TestFunction.lineDerivCLM_apply,
    TestFunction.lineDerivCLM_apply, D.includeTest_coe]

theorem includeTest_dt (ha : a ≤ s) (hb : t ≤ b) (φ : D.Test s t) :
    D.includeTest ha hb (dt φ) = dt (D.includeTest ha hb φ) := by
  apply TestFunction.ext
  intro y
  rw [D.includeTest_coe, dt, dt, TestFunction.lineDerivCLM_apply,
    TestFunction.lineDerivCLM_apply, D.includeTest_coe]

theorem includeTest_lap (ha : a ≤ s) (hb : t ≤ b) (φ : D.Test s t) :
    D.includeTest ha hb (lap φ) = lap (D.includeTest ha hb φ) := by
  simp only [lap, map_sum, includeTest_dx]

variable {D} {u : D.Path} {f : Force d} {i : Fin d} {φ : D.Test s t}

theorem tested_includeTest (ha : a ≤ s) (hb : t ≤ b) :
    tested u f i (D.includeTest ha hb φ) = tested u f i φ := by
  funext r y
  simp only [tested, ← includeTest_dt, ← includeTest_dx, ← includeTest_lap, includeTest_coe]

theorem test_zero_outside (φ : D.Test s t) {r : ℝ} (hr : r ∉ Ioo s t) (y : Point d) :
    φ (r,y) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hr (φ.tsupport_subset h).1

theorem tested_zero_outside {r : ℝ} (hr : r ∉ Ioo s t) (y : Point d) :
    tested u f i φ r y = 0 := by
  simp [tested, test_zero_outside _ hr]

theorem Momentum.restrict {p : D.Pressure a b} (h : Momentum u f p)
    (ha : a ≤ s) (hb : t ≤ b) : Momentum u f (D.restrictPressure ha hb p) := by
  intro i φ
  have H := h i (D.includeTest ha hb φ)
  rw [tested_includeTest, ← includeTest_dx] at H
  refine ⟨ae_mono (timeMeasure_mono ha hb) H.1,
    H.2.1.mono_measure (timeMeasure_mono ha hb), ?_⟩
  rw [D.restrictPressure_apply, ← H.2.2]
  have hz (r : ℝ) (hr : r ∉ Ioo s t) : (∫ y, tested u f i φ r y ∂D.bulk) = 0 := by
    simp only [tested_zero_outside hr, integral_zero]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hz).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioo a b) fun r hr => hz r (fun hr' => hr (Ioo_subset_Ioo ha hb hr'))).symm

theorem TimeH1.restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → D.Bulk E} {g : ℝ → D.Derivs E} (h : D.TimeH1 v g a b)
    (ha : a ≤ s) (hb : t ≤ b) : D.TimeH1 v g s t :=
  ⟨h.1.mono_measure (timeMeasure_mono ha hb), h.2.1.mono_measure (timeMeasure_mono ha hb),
    ae_mono (timeMeasure_mono ha hb) h.2.2⟩

theorem EnergyFrom.shorten {g : ℝ → D.Derivs (Point d)} (h : D.EnergyFrom u g f s b)
    (hb : t ≤ b) : D.EnergyFrom u g f s t :=
  fun r hr => h r (Icc_subset_Icc le_rfl hb hr)

variable {x : D.Velocity}

/-- Restart from a time where the velocity is strongly continuous and the
energy inequality holds, with no choice of a new continuation. -/
theorem LerayHopf.restrictAt (h : D.LerayHopf x f u a b)
    (ha : a ≤ s) (hb : t ≤ b) (hc : ContinuousWithinAt u (Icc a b) s)
    {g : ℝ → D.Derivs (Point d)} (hg : D.TimeH1 u g a b)
    (he : D.EnergyFrom u g f s b)
    (hl : ∀ᵐ r ∂timeMeasure a b, D.EnergyFrom u g f r b) :
    D.LerayHopf (u s) f u s t where
  initial := rfl
  strong_initial := hc.mono (Icc_subset_Icc ha hb)
  weak := fun y => (h.weak y).mono (Icc_subset_Icc ha hb)
  values := fun r hr => h.values r (Icc_subset_Icc ha hb hr)
  bounded := h.bounded.mono_measure (timeMeasure_mono ha hb)
  dirichlet := ae_mono (timeMeasure_mono ha hb) h.dirichlet
  momentum := by
    obtain ⟨p,hp⟩ := h.momentum
    exact ⟨_, hp.restrict ha hb⟩
  spatial_work := ae_mono (timeMeasure_mono ha hb) h.spatial_work
  work := h.work.mono_measure (timeMeasure_mono ha hb)
  energy := ⟨g, hg.restrict ha hb, he.shorten hb,
    ae_mono (timeMeasure_mono ha hb) (hl.mono fun _ hr => hr.shorten hb)⟩

theorem LerayHopf.shorten (h : D.LerayHopf x f u a b)
    (hb : t ≤ b) : D.LerayHopf x f u a t := by
  obtain ⟨g,hg,he,hl⟩ := h.energy
  have hh := h.restrictAt le_rfl hb h.strong_initial hg he hl
  rwa [h.initial] at hh

theorem LerayHopf.restart_ae (h : D.LerayHopf x f u a b) :
    ∀ᵐ r ∂timeMeasure a b, u r ∈ D.V ∧ ContinuousWithinAt u (Icc a b) r ∧
      ∀ q ∈ Icc r b, D.LerayHopf (u r) f u r q := by
  obtain ⟨g, hg, _, hl⟩ := h.energy
  filter_upwards [h.dirichlet, h.strong_ae, hl, ae_restrict_mem measurableSet_Ioo]
    with r hv hc he hr
  exact ⟨hv, hc, fun q hq => h.restrictAt hr.1.le hq.2 hc hg he hl⟩

/-- In particular the prescribed free trajectory can be restarted from V
inside every nontrivial subinterval. -/
theorem Free.restart (h : D.Free u a b) (ha : a ≤ s) (hst : s < t) (hb : t ≤ b) :
    ∃ r ∈ Ioo s t, u r ∈ D.V ∧ ContinuousWithinAt u (Icc a b) r ∧
      ∀ q ∈ Icc r b, D.Free u r q :=
  exists_time (LerayHopf.restart_ae h) ha hst hb

variable {Γ : Set (Point d)} {c : ℝ → D.Wall ℝ}

theorem WeakControlled.restrictAt (h : D.WeakControlled Γ x u a b)
    (ha : a ≤ s) (hb : t ≤ b) (hc : ContinuousWithinAt u (Icc a b) s) :
    D.WeakControlled Γ (u s) u s t where
  initial := rfl
  strong_initial := hc.mono (Icc_subset_Icc ha hb)
  weak := fun y => (h.weak y).mono (Icc_subset_Icc ha hb)
  values := fun r hr => h.values r (Icc_subset_Icc ha hb hr)
  spatial := by
    obtain ⟨g,hg⟩ := h.spatial
    exact ⟨g,hg.restrict ha hb⟩
  admissible := ae_mono (timeMeasure_mono ha hb) h.admissible
  momentum := by
    obtain ⟨p,hp⟩ := h.momentum
    exact ⟨_, hp.restrict ha hb⟩

theorem TimeTraceHalf.restrict (h : D.TimeTraceHalf c a b)
    (ha : a ≤ s) (hb : t ≤ b) : D.TimeTraceHalf c s t := by
  obtain ⟨hm,v,g,hg,hc⟩ := h
  exact ⟨hm.mono_measure (timeMeasure_mono ha hb), v, g, hg.restrict ha hb,
    ae_mono (timeMeasure_mono ha hb) hc⟩

theorem NormalControlled.restrictAt (h : D.NormalControlled Γ x c u a b)
    (ha : a ≤ s) (hb : t ≤ b) (hc : ContinuousWithinAt u (Icc a b) s) :
    D.NormalControlled Γ (u s) c u s t where
  toWeakControlled := h.toWeakControlled.restrictAt ha hb hc
  regular := h.regular.restrict ha hb
  off_patch := ae_mono (timeMeasure_mono ha hb) h.off_patch
  flux := ae_mono (timeMeasure_mono ha hb) h.flux
  normal := ae_mono (timeMeasure_mono ha hb) h.normal

theorem NormalControlled.shorten (h : D.NormalControlled Γ x c u a b) (hb : t ≤ b) :
    D.NormalControlled Γ x c u a t := by
  have hh := h.restrictAt le_rfl hb h.strong_initial
  rwa [h.initial] at hh

end
end Domain
end NavierStokes
