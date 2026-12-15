module

public import NavierStokes.Strong.Field
public import NavierStokes.Strong.Control
public import NavierStokes.Linear.Physical
public import NavierStokes.Spaces.Whitney
import Mathlib.Tactic.Linarith

/-! # A single smooth global background and uniform short-time perturbations -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open Linear Domain

variable {n : ℕ} {D : Domain n} {u : D.Path} {p q T a b s M : ℝ}

/-- Use the exact same space-time representative on the entire closed cylinder. -/
theorem Window.background (h : Window D u p q T) :
    ∃ G : Background n, HasCompactSupport G.field ∧
      EqOn (field u) G.field (Icc p q ×ˢ closure D.carrier) ∧
      ∀ t ∈ Icc p q, ⇑(u t) =ᵐ[D.bulk] fun x => G.field (t,x) := by
  obtain ⟨g,hg,hc,he⟩ := D.extend_cylinder h.joint
  refine ⟨⟨g,hg⟩,hc,he,fun t ht => (h.represents t ht).symm.trans ?_⟩
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact he ⟨ht,subset_closure hx⟩

section Abstract

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {B : ℝ → V →L[ℝ] H}

theorem BoundedDrift.restrict (h : BoundedDrift B p q M) (ha : p ≤ a) (hb : b ≤ q) :
    BoundedDrift B a b M :=
  ⟨h.continuous.mono (Icc_subset_Icc ha hb),fun t ht => h.bound t (Icc_subset_Icc ha hb ht)⟩

theorem exists_drift_bound (p q : ℝ) (h : Continuous B) :
    ∃ M : ℝ, 0 ≤ M ∧ BoundedDrift B p q M := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn : ContinuousOn B (Icc p q))
  exact ⟨|K|,abs_nonneg K,h.continuousOn,fun t ht => (hK t ht).trans (le_abs_self _)⟩

end Abstract

theorem forward_bound (G : Background n) (D : Domain n) (p q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.forward D) p q M :=
  exists_drift_bound p q (G.forward_smooth D).continuous

theorem reversed_bound (G : Background n) (D : Domain n) (a s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.reversed D a s) a s M :=
  exists_drift_bound a s (G.reversed_smooth D a s).continuous

end NavierStokes.Strong
