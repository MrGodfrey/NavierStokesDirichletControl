module

public import NavierStokes.Linear.SupportWindow

/-! # Observation-independent interface for localized controls -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes


def UniformSupport {n : ℕ} (D : Domain n) (G : Background n) (S : Set (Point n))
    (p q : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ a h, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 → ∀ x : D.VGraph,
    ∃ f, ∃ hs : Supported D G S a (a+h) (a+h/3) (h/6) x f,
      ‖hs.mem.toLp _‖ ≤ Real.exp (C * (h^4)⁻¹) * ‖D.massInclusion x‖

theorem Observes.uniformSupport {n : ℕ} [NeZero n] {D : Domain n} {G : Background n}
    {S : Set (Point n)} {p q κ L R : ℝ} (hw : Observes D G S p q κ L R)
    (hS : MeasurableSet S) (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hR : 0 ≤ R) :
    UniformSupport D G S p q := hw.supported hS hκ hL hR

end NavierStokes.Linear
