module

public import NavierStokes.Energy.NormalLimit
public import NavierStokes.Energy.NormalPassage
public import NavierStokes.Energy.MixedBalance
public import NavierStokes.Equations.RegularTimes

/-!
# Energy and strong times of the limit with free normal trace
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

open Energy

variable {d : ℕ} [NeZero d] {D : Domain d} {Γ : Set (Point d)} {a b : ℝ}
  {hd : d = 2 ∨ d = 3} {y : D.Velocity} {w : ∀ n, ℝ → D.mixedTrial Γ n} {φ : ℕ → ℕ}
  {u : D.Path} {v : ℝ → D.NormalGraph Γ}

theorem SolvesMixed.normalEnergyFrom {n : ℕ} {x : ℝ → D.mixedTrial Γ n} {s : ℝ}
    (hx : D.SolvesMixed Γ hd a b y n x) (hs : s ∈ Icc a b) :
    D.NormalEnergyFrom Γ (fun t => D.normalEmbed Γ (D.mixedLift Γ n (x t)))
      (fun t => D.mixedLift Γ n (x t)) s b := by
  intro t ht
  simp only [D.mixedLift_image]
  exact (D.mixed_balance Γ hx hs ht).le

theorem NormalLimit.start_subsequence (h : D.NormalLimit Γ hd a b y w φ u v) :
    Tendsto (fun n => D.normalEmbed Γ (D.mixedLift Γ (φ n) (w (φ n) a))) atTop (𝓝 (u a)) := by
  exact (h.start.comp h.strict.tendsto_atTop).mono_right (congrArg nhds h.initial.symm).le

set_option maxHeartbeats 600000 in
theorem NormalLimit.energy (h : D.NormalLimit Γ hd a b y w φ u v) (hab : a ≤ b) :
    D.NormalEnergyFrom Γ u v a b ∧ ∀ᵐ s ∂timeMeasure a b, D.NormalEnergyFrom Γ u v s b := by
  exact D.normal_energy_limit Γ (f := fun n t => D.mixedLift Γ (φ n) (w (φ n) t))
    hab h.graph (fun _ ht z => (h.point z).tendsto_at ht)
    (fun n _ hs => (h.approx (φ n)).normalEnergyFrom hs)
    h.mass h.strong h.start_subsequence

theorem NormalLimit.strong_initial (h : D.NormalLimit Γ hd a b y w φ u v) (hab : a ≤ b) :
    ContinuousWithinAt u (Icc a b) a :=
  @Dissipates.strong_initial (D.NormalGraph Γ) D.Velocity (D.Derivs (Point d))
    _ (D.normalGraphInnerProduct Γ) _ _ _ _ a b v u (D.normalGradient Γ)
    (h.energy hab).1 hab h.weakOn

theorem NormalLimit.strong_ae (h : D.NormalLimit Γ hd a b y w φ u v) (hab : a ≤ b) :
    ∀ᵐ t ∂timeMeasure a b, ContinuousWithinAt u (Icc a b) t :=
  @Dissipates.strong_ae (D.NormalGraph Γ) D.Velocity (D.Derivs (Point d))
    _ (D.normalGraphInnerProduct Γ) _ _ _ _ a b v u (D.normalGradient Γ)
    (h.energy hab).1 (h.energy hab).2 h.weakOn

theorem NormalLimit.growth (h : D.NormalLimit Γ hd 0 b y w φ u v) (hb : 0 ≤ b) :
    Growth u b :=
  @growth_of_dissipation d D (D.NormalGraph Γ) (D.Derivs (Point d))
    _ (D.normalGraphInnerProduct Γ) _ _ (D.normalGradient Γ) u v b
    (h.energy hb).1 (h.energy hb).2

theorem NormalLimit.normal_ae (h : D.NormalLimit Γ hd a b y w φ u v) :
    ∀ᵐ t ∂timeMeasure a b, u t ∈ D.VNormal Γ := by
  filter_upwards [h.identify] with t ht
  rw [← ht]
  exact D.normalEmbed_mem Γ _

theorem NormalLimit.exists_normal_time (h : D.NormalLimit Γ hd a b y w φ u v) (hab : a < b) :
    ∃ t ∈ Ioo a b, ContinuousWithinAt u (Icc a b) t ∧ u t ∈ D.VNormal Γ := by
  exact exists_time ((h.strong_ae hab.le).and h.normal_ae) le_rfl hab le_rfl

end NavierStokes.Domain
