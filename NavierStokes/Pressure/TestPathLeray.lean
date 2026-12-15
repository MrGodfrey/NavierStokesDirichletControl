module

public import NavierStokes.Pressure.TestPathLoad
public import NavierStokes.Energy.PhysicalInitial
public import NavierStokes.Equations.RegularTimes

/-!
# Assembling the Leray–Hopf solution

The weak equation and the energy inequality can both be given in terms of
a graph path. Weak continuity of the specified velocity then supplies the
constraints at all times, including the endpoints.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {a b : ℝ} {x : D.Velocity} {u : D.Path} {f : Force d}
  {hd : d = 2 ∨ d = 3} {v : ℝ → D.VGraph} {F : ℝ → D.VDual}

theorem graph_velocity_memLp (hv : MemLp v 2 (timeMeasure a b))
    (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t) :
    MemLp u 2 (timeMeasure a b) :=
  (D.VEmbed.comp_memLp' hv).ae_eq he

theorem graph_dirichlet (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t) :
    ∀ᵐ t ∂timeMeasure a b, u t ∈ D.V := by
  filter_upwards [he] with t ht
  rw [← ht]
  exact D.VEmbed_mem _

theorem weak_bounded (hw : D.WeakOn u a b) (hu : MemLp u 2 (timeMeasure a b)) :
    MemLp u ⊤ (timeMeasure a b) := by
  obtain ⟨M,hM⟩ := weak_dual_bound hw
  refine MemLp.of_bound hu.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [innerSL_apply_norm] using hM t (Ioo_subset_Icc_self ht)

theorem graph_work (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t)
    (hF : ∀ᵐ t ∂timeMeasure a b, ∀ z : D.VGraph,
      F t z = ∫ x, ⟪f (t,x), D.VEmbed z x⟫ ∂D.bulk) :
    (fun t => F t (v t)) =ᵐ[timeMeasure a b] D.power u f := by
  filter_upwards [he,hF] with t ht ht'
  rw [ht',ht]
  rfl

theorem GraphWeak.lerayHopf (h : GraphWeak hd v F a b) (hv : MemLp v 2 (timeMeasure a b))
    (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t) (hf : Continuous f)
    (hF : ∀ᵐ t ∂timeMeasure a b, ∀ z : D.VGraph,
      F t z = ∫ x, ⟪f (t,x), D.VEmbed z x⟫ ∂D.bulk)
    (initial : u a = x) (strong_initial : ContinuousWithinAt u (Icc a b) a)
    (weak : D.WeakOn u a b) (values : ∀ t ∈ Icc a b, u t ∈ D.H)
    (bounded : MemLp u ⊤ (timeMeasure a b))
    (energy : D.EnergyFrom u (fun t => (v t).val.snd) f a b)
    (energy_ae : ∀ᵐ s ∂timeMeasure a b, D.EnergyFrom u (fun t => (v t).val.snd) f s b) :
    D.LerayHopf x f u a b := by
  have hu := graph_velocity_memLp hv he
  exact ⟨initial, strong_initial, weak, values, bounded, graph_dirichlet he,
    h.momentum hu he hf hF, ae_of_all _ fun t => body_work_spatial hf t (u t),
    body_work_time hf hu, _, D.timeH1_of_graph hu hv he, energy, energy_ae⟩

theorem GraphWeak.lerayHopf_zero (h : GraphWeak hd v 0 a b) (hv : MemLp v 2 (timeMeasure a b))
    (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t)
    (initial : u a = x) (strong_initial : ContinuousWithinAt u (Icc a b) a)
    (weak : D.WeakOn u a b) (values : ∀ t ∈ Icc a b, u t ∈ D.H)
    (bounded : MemLp u ⊤ (timeMeasure a b))
    (energy : D.EnergyFrom u (fun t => (v t).val.snd) 0 a b)
    (energy_ae : ∀ᵐ s ∂timeMeasure a b, D.EnergyFrom u (fun t => (v t).val.snd) 0 s b) :
    D.LerayHopf x 0 u a b :=
  h.lerayHopf hv he continuous_zero (ae_of_all _ fun _ _ => by simp)
    initial strong_initial weak values bounded energy energy_ae

theorem GraphWeak.lerayHopf_body {hf : Continuous f} (h : GraphWeak hd v (bodyLoad D hf) a b)
    (hv : MemLp v 2 (timeMeasure a b)) (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t)
    (initial : u a = x) (strong_initial : ContinuousWithinAt u (Icc a b) a)
    (weak : D.WeakOn u a b) (values : ∀ t ∈ Icc a b, u t ∈ D.H)
    (bounded : MemLp u ⊤ (timeMeasure a b))
    (energy : D.EnergyFrom u (fun t => (v t).val.snd) f a b)
    (energy_ae : ∀ᵐ s ∂timeMeasure a b, D.EnergyFrom u (fun t => (v t).val.snd) f s b) :
    D.LerayHopf x f u a b :=
  h.lerayHopf hv he hf (ae_of_all _ (bodyLoad_apply D hf))
    initial strong_initial weak values bounded energy energy_ae

theorem GraphWeak.lerayHopf_of_graph (h : GraphWeak hd v F a b) (hv : MemLp v 2 (timeMeasure a b))
    (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t) (hf : Continuous f)
    (hF : ∀ᵐ t ∂timeMeasure a b, ∀ z : D.VGraph,
      F t z = ∫ x, ⟪f (t,x), D.VEmbed z x⟫ ∂D.bulk)
    (hab : a < b) (initial : u a = x) (weak : D.WeakOn u a b)
    (hEnergy : D.GraphEnergyFrom u v F 1 a b ∧
      ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom u v F 1 s b) :
    D.LerayHopf x f u a b := by
  obtain ⟨h₁,h₂⟩ := Domain.energy_of_graph hEnergy (graph_work he hF)
  have hu := graph_velocity_memLp hv he
  refine h.lerayHopf hv he hf hF initial (h₁.strong_initial hab.le weak (body_work_time hf hu))
    weak ?_ (weak_bounded weak hu) h₁ h₂
  intro t ht
  exact D.closure_V_subset_H (weak.mem_closure hab D.VSpace (graph_dirichlet he) ht)

theorem GraphWeak.lerayHopf_of_graph_zero (h : GraphWeak hd v 0 a b)
    (hv : MemLp v 2 (timeMeasure a b)) (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t)
    (hab : a < b) (initial : u a = x) (weak : D.WeakOn u a b)
    (hEnergy : D.GraphEnergyFrom u v 0 1 a b ∧
      ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom u v 0 1 s b) :
    D.LerayHopf x 0 u a b :=
  h.lerayHopf_of_graph hv he continuous_zero (ae_of_all _ fun _ _ => by simp)
    hab initial weak hEnergy

theorem GraphWeak.lerayHopf_of_graph_body {hf : Continuous f}
    (h : GraphWeak hd v (bodyLoad D hf) a b) (hv : MemLp v 2 (timeMeasure a b))
    (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t)
    (hab : a < b) (initial : u a = x) (weak : D.WeakOn u a b)
    (hEnergy : D.GraphEnergyFrom u v (bodyLoad D hf) 1 a b ∧
      ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom u v (bodyLoad D hf) 1 s b) :
    D.LerayHopf x f u a b :=
  h.lerayHopf_of_graph hv he hf (ae_of_all _ (bodyLoad_apply D hf)) hab initial weak hEnergy

end
end NavierStokes.Pressure
