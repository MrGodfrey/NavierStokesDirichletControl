module

public import NavierStokes.Energy.PhysicalSequence
public import NavierStokes.Energy.WeakEnergy
public import NavierStokes.Equations.Weak
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Passing physical Galerkin energy balances to the limit

The velocity has genuine values at every time. The graph representative
is only used inside time integrals. A further subsequence selected for
almost-everywhere convergence supplies strong starting values.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes

namespace Energy

theorem path_ae_subseq {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {μ : Measure α} {f : ℕ → α → H} {u : α → H} (hf : ∀ n, MemLp (f n) 2 μ)
    (hu : MemLp u 2 μ)
    (ht : Tendsto (fun n => lpNorm (fun t => f n t - u t) 2 μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ t ∂μ, Tendsto (fun n => f (φ n) t) atTop (𝓝 (u t)) := by
  have he : Tendsto (fun n => eLpNorm (f n - u) 2 μ) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_iff (fun n => ((hf n).sub hu).eLpNorm_ne_top)
      ENNReal.zero_ne_top).mp
    rw [ENNReal.toReal_zero]
    exact ht
  exact (tendstoInMeasure_of_tendsto_eLpNorm (f := f) (g := u) (by norm_num) he).exists_seq_tendsto_ae

end Energy

namespace Domain

open Energy

variable {d : ℕ} (D : Domain d) {a b s t ν : ℝ} {g : ℝ → D.VDual}
  {u : D.Path} {v : ℕ → ℝ → D.VGraph} {w : ℝ → D.VGraph}

/-- Gradient projection from the actual test graph. -/
def graphDerivative : D.VGraph →L[ℝ] D.Derivs (Point d) :=
  (WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))).comp D.VGraph.subtypeL

theorem timeH1_of_graph (hu : MemLp u 2 (timeMeasure a b))
    (hw : MemLp w 2 (timeMeasure a b)) (he : (fun r => D.VEmbed (w r)) =ᵐ[timeMeasure a b] u) :
    D.TimeH1 u (fun r => (w r).val.snd) a b := by
  refine ⟨hu, hw.continuousLinearMap_comp D.graphDerivative, ?_⟩
  filter_upwards [he] with r hr
  rw [← hr]
  exact D.VEmbed_hasGrad _

/-- Twice the energy inequality, allowing any viscosity and dual load. -/
def GraphEnergyFrom (U : D.Path) (W : ℝ → D.VGraph) (F : ℝ → D.VDual) (ν s b : ℝ) : Prop :=
  ∀ t ∈ Icc s b, ‖U t‖ ^ 2 + 2 * ν * (∫ r in Ioc s t, ‖(W r).val.snd‖ ^ 2) ≤
    ‖U s‖ ^ 2 + 2 * (∫ r in Ioc s t, F r (W r))

theorem graphEnergy_limit (hν : 0 ≤ ν) (hg : MemLp g 2 (timeMeasure a b))
    (h : WeakL2 (timeMeasure a b) atTop v w)
    (hweak : ∀ t ∈ Icc a b, ∀ z : D.Velocity,
      Tendsto (fun n => ⟪z, D.VEmbed (v n t)⟫) atTop (𝓝 ⟪z, u t⟫))
    (hbal : ∀ n, D.GraphEnergyFrom (fun r => D.VEmbed (v n r)) (v n) g ν s b)
    (hs : a ≤ s) (hstart : Tendsto (fun n => D.VEmbed (v n s)) atTop (𝓝 (u s))) :
    D.GraphEnergyFrom u w g ν s b := by
  intro t ht
  exact (h.interval hs ht.2).energy_dual D.graphDerivative hν
    (hg.mono_measure (timeMeasure_Ioc_le hs ht.2)) hstart
    (hweak t ⟨hs.trans ht.1, ht.2⟩) (Eventually.of_forall fun n => hbal n t ht)

theorem graphEnergy_initial_ae (hν : 0 ≤ ν) (hg : MemLp g 2 (timeMeasure a b))
    (h : WeakL2 (timeMeasure a b) atTop v w)
    (hweak : ∀ t ∈ Icc a b, ∀ z : D.Velocity,
      Tendsto (fun n => ⟪z, D.VEmbed (v n t)⟫) atTop (𝓝 ⟪z, u t⟫))
    (hbal : ∀ n, ∀ s ∈ Icc a b, D.GraphEnergyFrom (fun r => D.VEmbed (v n r)) (v n) g ν s b)
    (hab : a ≤ b) (hstart : Tendsto (fun n => D.VEmbed (v n a)) atTop (𝓝 (u a)))
    (hu : MemLp u 2 (timeMeasure a b))
    (ht : Tendsto (fun n => lpNorm (fun t => D.VEmbed (v n t) - u t) 2 (timeMeasure a b))
      atTop (𝓝 0)) :
    D.GraphEnergyFrom u w g ν a b ∧ ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom u w g ν s b := by
  refine ⟨D.graphEnergy_limit hν hg h hweak (fun n => hbal n a (left_mem_Icc.mpr hab))
    le_rfl hstart, ?_⟩
  obtain ⟨φ, hφ, hpt⟩ := Energy.path_ae_subseq
    (fun n => (h.mem n).continuousLinearMap_comp D.VEmbed) hu ht
  filter_upwards [hpt, ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
    with s hstrong hs
  exact D.graphEnergy_limit hν hg (h.comp hφ.tendsto_atTop)
    (fun t ht z => (hweak t ht z).comp hφ.tendsto_atTop)
    (fun n => hbal (φ n) s (Ioo_subset_Icc_self hs)) hs.1.le hstrong

/-- The actual finite-dimensional balance, expressed using the lifted
physical velocities and the same subinterval convention as EnergyFrom. -/
theorem free_graphEnergyFrom {hd : d = 2 ∨ d = 3} {n : ℕ} {y : D.Velocity}
    {q : ℝ → D.trial n} (hq : D.SolvesFree hd ν g a b y n q) (hs : s ∈ Icc a b) :
    D.GraphEnergyFrom (fun r => D.VEmbed (D.trialLift n (q r)))
      (fun r => D.trialLift n (q r)) g ν s b := by
  intro t ht
  have he := (D.free_balance hq hs (show t ∈ Icc a b from ⟨hs.1.trans ht.1, ht.2⟩)).2
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1] at he
  simp only [D.trialLift_image]
  exact he.le

/-- A subsequence of arbitrary Galerkin indices inherits the two
families of inequalities. -/
theorem free_limit_energy {hd : d = 2 ∨ d = 3} {y : D.Velocity}
    {φ : ℕ → ℕ} {q : ∀ n, ℝ → D.trial (φ n)}
    (hq : ∀ n, D.SolvesFree hd ν g a b y (φ n) (q n))
    (hlift : ∀ n r, v n r = D.trialLift (φ n) (q n r))
    (hν : 0 ≤ ν) (hg : MemLp g 2 (timeMeasure a b))
    (h : WeakL2 (timeMeasure a b) atTop v w)
    (hweak : ∀ t ∈ Icc a b, ∀ z : D.Velocity,
      Tendsto (fun n => ⟪z, D.VEmbed (v n t)⟫) atTop (𝓝 ⟪z, u t⟫))
    (hab : a ≤ b) (hstart : Tendsto (fun n => D.VEmbed (v n a)) atTop (𝓝 (u a)))
    (hu : MemLp u 2 (timeMeasure a b))
    (ht : Tendsto (fun n => lpNorm (fun t => D.VEmbed (v n t) - u t) 2 (timeMeasure a b))
      atTop (𝓝 0)) :
    D.GraphEnergyFrom u w g ν a b ∧ ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom u w g ν s b := by
  refine D.graphEnergy_initial_ae hν hg h hweak ?_ hab hstart hu ht
  intro n s hs
  rw [show v n = fun r => D.trialLift (φ n) (q n r) by exact funext (hlift n)]
  exact D.free_graphEnergyFrom (hq n) hs

variable {D}

/-- The variational energy inequality supplies the original bulk-energy
predicate when the work density agrees almost everywhere. -/
theorem GraphEnergyFrom.energyFrom {f : Force d} (h : D.GraphEnergyFrom u w g 1 s b)
    (hs : a ≤ s) (hwork : (fun t => g t (w t)) =ᵐ[timeMeasure a b] D.power u f) :
    D.EnergyFrom u (fun t => (w t).val.snd) f s b := by
  intro t ht
  have he := h t ht
  rw [mul_one, integral_congr_ae (hwork.filter_mono (ae_mono (timeMeasure_Ioc_le hs ht.2)))] at he
  exact he

theorem energy_of_graph {f : Force d}
    (he : D.GraphEnergyFrom u w g 1 a b ∧
      ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom u w g 1 s b)
    (hwork : (fun t => g t (w t)) =ᵐ[timeMeasure a b] D.power u f) :
    D.EnergyFrom u (fun t => (w t).val.snd) f a b ∧
      ∀ᵐ s ∂timeMeasure a b, D.EnergyFrom u (fun t => (w t).val.snd) f s b := by
  refine ⟨he.1.energyFrom le_rfl hwork, ?_⟩
  filter_upwards [he.2, ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
    with s h hs
  exact h.energyFrom hs.1.le hwork

end Domain
end NavierStokes
