module

public import NavierStokes.Pressure.Split
public import NavierStokes.Pressure.Interface

/-!
# Crossing an interior time in the momentum equation

The two pressures need not be related or bounded near the join. The
velocity is weakly continuous across it. A single distribution on the
larger cylinder is reconstructed after removing the join.
-/

@[expose] public section

namespace NavierStokes

open Set Filter MeasureTheory
open scoped ContDiff Topology Distributions

variable {d : ℕ} {D : Domain d} {a b c : ℝ} {u v : D.Path} {f : Force d}

namespace Pressure

theorem evolution_iff (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f) :
    (∃ p : D.Pressure a b, Domain.Momentum u f p) ↔
    SolenoidalTests (fun i => residual i hu hf) := by
  rw [← pressure_iff]
  exact exists_congr fun p => momentum_iff hu hf p

theorem solenoidal_of_sides (hac : a < c) (hcb : c < b)
    (hw : D.WeakOn u a b) (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f)
    {p : D.Pressure a c} {q : D.Pressure c b}
    (hp : Domain.Momentum u f p) (hq : Domain.Momentum u f q) :
    SolenoidalTests (fun i => residual i hu hf) := by
  intro X hx
  rw [← action_integral]
  have ha := action_integrable hu hf X
  have hb := testPair_continuous hw X
  apply remove_interface hac hcb ha hb
  intro χ hχ hz
  have hi := vanishes_split hu hf hac.le hcb.le hp hq X hx hχ hz
  rw [← action_integral] at hi
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hχ.continuous.continuousOn
  have h₁ : Integrable (fun t => χ t * action u f X t) (timeMeasure a b) :=
    ha.bdd_mul hχ.continuous.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Ioo_subset_Icc_self ht))
  have h₂ : Integrable (fun t => deriv χ t * testPair u X t) (timeMeasure a b) :=
    (((hχ.continuous_deriv (by simp)).continuousOn.mul hb).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  simp only [scale_action hχ hf] at hi
  rw [integral_sub h₁ h₂] at hi
  exact sub_eq_zero.mp hi

end Pressure

namespace Domain

theorem Momentum.congr_path {p : D.Pressure a b} (h : Momentum u f p)
    (he : u =ᵐ[timeMeasure a b] v) : Momentum v f p := by
  intro i φ
  have hs : ∀ᵐ t ∂timeMeasure a b, tested u f i φ t = tested v f i φ t := by
    filter_upwards [he] with t ht
    funext x
    simp only [tested,ht]
  have hi : (fun t => ∫ x, tested u f i φ t x ∂D.bulk) =ᵐ[timeMeasure a b]
      (fun t => ∫ x, tested v f i φ t x ∂D.bulk) := by
    filter_upwards [hs] with t ht
    rw [ht]
  obtain ⟨h₁,h₂,h₃⟩ := h i φ
  refine ⟨?_,h₂.congr hi,(integral_congr_ae hi).symm.trans h₃⟩
  filter_upwards [h₁,hs] with t ht hs'
  exact hs' ▸ ht

theorem Momentum.of_sides (hac : a ≤ c) (hcb : c ≤ b)
    (hw : D.WeakOn u a b) (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f)
    (hp : ∃ p : D.Pressure a c, Momentum u f p)
    (hq : ∃ q : D.Pressure c b, Momentum u f q) :
    ∃ r : D.Pressure a b, Momentum u f r := by
  rcases hac.eq_or_lt with rfl | hac
  · exact hq
  rcases hcb.eq_or_lt with rfl | hcb
  · exact hp
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact (Pressure.evolution_iff hu hf).mpr
    (Pressure.solenoidal_of_sides hac hcb hw hu hf hp hq)

end Domain
end NavierStokes
