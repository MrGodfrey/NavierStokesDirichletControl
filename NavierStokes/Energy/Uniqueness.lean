module

public import NavierStokes.Energy.UniquenessEnergy
public import NavierStokes.Energy.UniquenessGronwall

/-! # Weak–strong uniqueness and arbitrary early restarts of a prescribed free trajectory -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {a b : ℝ} {x : D.Velocity}
  {u : D.Path} {v w : ℝ → D.VGraph} {f : ℝ → D.Velocity}

/-- On the entire closed interval, including the final endpoint. -/
theorem LerayHopf.eq_strong (hd : d = 2 ∨ d = 3) (h : D.LerayHopf x 0 u a b)
    (hw : ContinuousOn w (Icc a b)) (h0 : D.VEmbed (w a) = x)
    (hf : MemLp f 2 (timeMeasure a b))
    (hp : ∀ t ∈ Icc a b, D.VEmbed (w t) = D.VEmbed (w a) + ∫ s in Ioc a t, f s)
    (hs : ∀ᵐ t ∂timeMeasure a b, ∀ z : D.VGraph, ⟪D.VEmbed z,f t⟫ +
      ⟪z.val.snd,(w t).val.snd⟫ + D.trilinear hd (w t) (w t) z = 0) :
    EqOn u (fun t => D.VEmbed (w t)) (Icc a b) := by
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with he | hab
  · have ht' := le_antisymm ht.1 (ht.2.trans he.ge)
    rw [← ht',h.initial]
    exact h0.symm
  obtain ⟨hi,C,hC,hb⟩ := h.relative_energy hd hab hw h0 hf hp hs
  exact sub_eq_zero.mp (norm_eq_zero.mp ((sq_nonpos_iff _).mp
    (Energy.zero_error hab.le hC hi hb t ht)))

/-- Every open subinterval contains a restart from which the given solution
agrees pointwise with any local strong flow, for its entire common lifetime. -/
theorem Free.restart_unique_strong (hd : d = 2 ∨ d = 3) (h : D.Free u a b)
    {s t : ℝ} (ha : a ≤ s) (hst : s < t) (hb : t ≤ b) :
    ∃ r ∈ Ioo s t, u r ∈ D.V ∧ D.Free u r b ∧
      ∀ q ∈ Icc r b, ∀ (w : ℝ → D.VGraph) (f : ℝ → D.Velocity),
      ContinuousOn w (Icc r q) → D.VEmbed (w r) = u r →
      MemLp f 2 (timeMeasure r q) →
      (∀ y ∈ Icc r q, D.VEmbed (w y) = D.VEmbed (w r) + ∫ z in Ioc r y, f z) →
      (∀ᵐ y ∂timeMeasure r q, ∀ z : D.VGraph, ⟪D.VEmbed z,f y⟫ +
        ⟪z.val.snd,(w y).val.snd⟫ + D.trilinear hd (w y) (w y) z = 0) →
      EqOn u (fun y => D.VEmbed (w y)) (Icc r q) := by
  obtain ⟨r,hr,hv,_,hfree⟩ := h.restart ha hst hb
  refine ⟨r,hr,hv,hfree b (right_mem_Icc.mpr (hr.2.le.trans hb)),?_⟩
  intro q hq w f hw h0 hf hp hs
  exact LerayHopf.eq_strong hd (hfree q hq) hw h0 hf hp hs

end NavierStokes.Domain
