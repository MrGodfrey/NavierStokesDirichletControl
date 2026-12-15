module

public import NavierStokes.Energy.VariableWork

/-!
# Graph energy inequalities for strongly convergent variable forces
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Energy

variable {d : ℕ} (D : Domain d) {a b s ν C : ℝ} {g : ℝ → D.VDual}
  {F : ℕ → ℝ → D.VDual} {u : D.Path} {v : ℕ → ℝ → D.VGraph} {w : ℝ → D.VGraph}

theorem variableGraphEnergy_limit (hν : 0 ≤ ν) (hg : MemLp g 2 (timeMeasure a b))
    (h : WeakL2 (timeMeasure a b) atTop v w)
    (hC : ∀ n, lpNorm (v n) 2 (timeMeasure a b) ≤ C)
    (hF : ∀ n, MemLp (F n) 2 (timeMeasure a b))
    (hforce : Tendsto (fun n => lpNorm (fun r => F n r - g r) 2 (timeMeasure a b))
      atTop (𝓝 0))
    (hweak : ∀ t ∈ Icc a b, ∀ z : D.Velocity,
      Tendsto (fun n => ⟪z, D.VEmbed (v n t)⟫) atTop (𝓝 ⟪z, u t⟫))
    (hbal : ∀ n, D.GraphEnergyFrom (fun r => D.VEmbed (v n r)) (v n) (F n) ν s b)
    (hs : a ≤ s) (hstart : Tendsto (fun n => D.VEmbed (v n s)) atTop (𝓝 (u s))) :
    D.GraphEnergyFrom u w g ν s b := by
  intro t ht
  exact (h.interval hs ht.2).energy_limit D.graphDerivative hν
    (hweak t ⟨hs.trans ht.1, ht.2⟩)
    ((hstart.norm.pow 2).add ((tendsto_const_nhds (x := (2 : ℝ))).mul
      (h.dual_varying_interval hs ht.2 hC hF hg hforce)))
    (Eventually.of_forall fun n => hbal n t ht)

theorem variableGraphEnergy_initial_ae (hν : 0 ≤ ν) (hg : MemLp g 2 (timeMeasure a b))
    (h : WeakL2 (timeMeasure a b) atTop v w)
    (hC : ∀ n, lpNorm (v n) 2 (timeMeasure a b) ≤ C)
    (hF : ∀ n, MemLp (F n) 2 (timeMeasure a b))
    (hforce : Tendsto (fun n => lpNorm (fun r => F n r - g r) 2 (timeMeasure a b))
      atTop (𝓝 0))
    (hweak : ∀ t ∈ Icc a b, ∀ z : D.Velocity,
      Tendsto (fun n => ⟪z, D.VEmbed (v n t)⟫) atTop (𝓝 ⟪z, u t⟫))
    (hbal : ∀ n, ∀ s ∈ Icc a b, D.GraphEnergyFrom (fun r => D.VEmbed (v n r)) (v n) (F n) ν s b)
    (hab : a ≤ b) (hstart : Tendsto (fun n => D.VEmbed (v n a)) atTop (𝓝 (u a)))
    (hu : MemLp u 2 (timeMeasure a b))
    (ht : Tendsto (fun n => lpNorm (fun t => D.VEmbed (v n t) - u t) 2 (timeMeasure a b))
      atTop (𝓝 0)) :
    D.GraphEnergyFrom u w g ν a b ∧ ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom u w g ν s b := by
  refine ⟨D.variableGraphEnergy_limit hν hg h hC hF hforce hweak
    (fun n => hbal n a (left_mem_Icc.mpr hab))
    le_rfl hstart, ?_⟩
  obtain ⟨φ, hφ, hpt⟩ := Energy.path_ae_subseq
    (fun n => (h.mem n).continuousLinearMap_comp D.VEmbed) hu ht
  filter_upwards [hpt, ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
    with s hstrong hs
  exact D.variableGraphEnergy_limit hν hg (h.comp hφ.tendsto_atTop)
    (fun n => hC (φ n)) (fun n => hF (φ n)) (hforce.comp hφ.tendsto_atTop)
    (fun t ht z => (hweak t ht z).comp hφ.tendsto_atTop)
    (fun n => hbal (φ n) s (Ioo_subset_Icc_self hs)) hs.1.le hstrong

end NavierStokes.Domain
