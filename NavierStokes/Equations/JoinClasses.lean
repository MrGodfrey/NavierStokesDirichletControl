module

public import NavierStokes.Equations.JoinEnergy

/-!
# Joining weak solutions once the momentum equation has been recovered

Only the velocity has to agree at the join. The wall control, trace
lifting, weak gradient and projected force representatives are handled
on the two open time intervals.
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {a b c : ℝ} {u v : D.Path} {f : Force d}
  {x y : D.Velocity} {Γ : Set (Point d)} {g h : ℝ → D.Wall ℝ}

theorem LerayHopf.join_of_momentum (hu : D.LerayHopf x f u a c) (hv : D.LerayHopf y f v c b)
    (hac : a ≤ c) (hcb : c ≤ b) (he : u c = v c)
    (hm : ∃ p : D.Pressure a b, Momentum (joinPath c u v) f p) :
    D.LerayHopf x f (joinPath c u v) a b where
  initial := (joinPath_left hac).trans hu.initial
  strong_initial := joinPath_initial hac hu.strong_initial hv.strong_initial he
  weak := hu.weak.join hv.weak hac hcb he
  values := by
    intro t ht
    rcases le_total t c with htc | hct
    · rw [joinPath_left htc]
      exact hu.values t ⟨ht.1, htc⟩
    · rw [joinPath_right_eq he hct]
      exact hv.values t ⟨hct, ht.2⟩
  bounded := joinPath_memLp hac hcb hu.bounded hv.bounded
  dirichlet := joinPath_ae hac hcb (P := fun _ w => w ∈ D.V) hu.dirichlet hv.dirichlet
  momentum := hm
  spatial_work := joinPath_ae hac hcb
    (P := fun t (w : D.Velocity) => Integrable (fun z => ⟪f (t,z), w z⟫) D.bulk)
    hu.spatial_work hv.spatial_work
  work := by
    rw [power_join]
    exact joinPath_integrable hac hcb hu.work hv.work
  energy := by
    obtain ⟨g₁, hg₁, e₁, ae₁⟩ := hu.energy
    obtain ⟨g₂, hg₂, e₂, ae₂⟩ := hv.energy
    have h₁ := hg₁.2.1.norm.integrable_sq
    have h₂ := hg₂.2.1.norm.integrable_sq
    exact ⟨_, hg₁.join hg₂ hac hcb, e₁.join e₂ hac he h₁ h₂ hu.work hv.work,
      energy_join_ae ae₁ e₂ ae₂ hac hcb he h₁ h₂ hu.work hv.work⟩

theorem WeakControlled.join_of_momentum (hu : D.WeakControlled Γ x u a c)
    (hv : D.WeakControlled Γ y v c b) (hac : a ≤ c) (hcb : c ≤ b) (he : u c = v c)
    (hm : ∃ p : D.Pressure a b, Momentum (joinPath c u v) 0 p) :
    D.WeakControlled Γ x (joinPath c u v) a b where
  initial := (joinPath_left hac).trans hu.initial
  strong_initial := joinPath_initial hac hu.strong_initial hv.strong_initial he
  weak := hu.weak.join hv.weak hac hcb he
  values := by
    intro t ht
    rcases le_total t c with htc | hct
    · rw [joinPath_left htc]
      exact hu.values t ⟨ht.1, htc⟩
    · rw [joinPath_right_eq he hct]
      exact hv.values t ⟨hct, ht.2⟩
  spatial := by
    obtain ⟨g₁, hg₁⟩ := hu.spatial
    obtain ⟨g₂, hg₂⟩ := hv.spatial
    exact ⟨_, hg₁.join hg₂ hac hcb⟩
  admissible := joinPath_ae hac hcb (P := fun _ w => w ∈ D.VGamma Γ)
    hu.admissible hv.admissible
  momentum := hm

theorem TimeTraceHalf.join (hg : D.TimeTraceHalf g a c) (hh : D.TimeTraceHalf h c b)
    (hac : a ≤ c) (hcb : c ≤ b) : D.TimeTraceHalf (joinPath c g h) a b := by
  obtain ⟨mg, v₁, w₁, hv₁, ht₁⟩ := hg
  obtain ⟨mh, v₂, w₂, hv₂, ht₂⟩ := hh
  exact ⟨joinPath_memLp hac hcb mg mh, _, _, hv₁.join hv₂ hac hcb,
    joinPath_ae₂ hac hcb (P := fun _ => D.HasTrace) ht₁ ht₂⟩

theorem NormalControlled.join_of_momentum (hu : D.NormalControlled Γ x g u a c)
    (hv : D.NormalControlled Γ y h v c b) (hac : a ≤ c) (hcb : c ≤ b) (he : u c = v c)
    (hm : ∃ p : D.Pressure a b, Momentum (joinPath c u v) 0 p) :
    D.NormalControlled Γ x (joinPath c g h) (joinPath c u v) a b where
  toWeakControlled := hu.toWeakControlled.join_of_momentum hv.toWeakControlled hac hcb he hm
  regular := hu.regular.join hv.regular hac hcb
  off_patch := joinPath_ae hac hcb (P := fun _ => D.OffPatchZero Γ)
    hu.off_patch hv.off_patch
  flux := joinPath_ae hac hcb
    (P := fun _ (w : D.Wall ℝ) => Integrable w D.surface ∧ (∫ z, w z ∂D.surface) = 0)
    hu.flux hv.flux
  normal := joinPath_ae₂ hac hcb
    (P := fun _ (w : D.Velocity) (q : D.Wall ℝ) => ∃ m : D.Wall (Point d),
      D.HasTrace w m ∧ ∀ᵐ z ∂D.surface, m z = q z • D.normal z)
    hu.normal hv.normal

end
end NavierStokes.Domain
