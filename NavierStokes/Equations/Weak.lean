module

public import NavierStokes.Spaces.Trace

/-!
# The momentum equation, pressure, and the energy solution classes

All velocities have a specified L² class at every time. Pressure is a
distribution on the open space-time cylinder. Scalar tests in each
coordinate give the distributional equation with the convective term
in divergence form. The iterated integrals use the spatial L² class
at the specified time. This avoids imposing joint measurability on
arbitrarily chosen representatives of a time-indexed family of classes.
-/

@[expose] public section

open Set MeasureTheory
open scoped Distributions RealInnerProductSpace

namespace NavierStokes

noncomputable section

variable {d : ℕ}

/-- A space-time body force, before passing to spatial L² classes. -/
abbrev Force (d : ℕ) := SpaceTime d → Point d

/-- The direction is fixed and independent of the scalar field. -/
def scalarForce (e : Point d) (ζ : SpaceTime d → ℝ) : Force d := fun p => ζ p • e

namespace Domain

variable (D : Domain d) {a b : ℝ}

abbrev Test (a b : ℝ) := 𝓓(D.cylinder a b, ℝ)
abbrev Pressure (a b : ℝ) := 𝓓'(D.cylinder a b, ℝ)

variable {D}

/-- Space derivative of a smooth test, still supported in the cylinder. -/
def dx (i : Fin d) (φ : D.Test a b) : D.Test a b :=
  TestFunction.lineDerivCLM ℝ ((0 : ℝ), axis i) φ

/-- Time derivative of a smooth test. -/
def dt (φ : D.Test a b) : D.Test a b :=
  TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : Point d)) φ

/-- Laplacian acts only in the spatial variables. -/
def lap (φ : D.Test a b) : D.Test a b := ∑ i : Fin d, dx i (dx i φ)

/-- The ith component, after moving derivatives onto the scalar test.
Pressure is accounted for separately in `Momentum`. -/
def tested (u : D.Path) (f : Force d) (i : Fin d) (φ : D.Test a b)
    (t : ℝ) (x : Point d) : ℝ :=
  -(u t x i) * dt φ (t,x)
    - (∑ j : Fin d, u t x i * u t x j * dx j φ (t,x))
    - u t x i * lap φ (t,x) - f (t,x) i * φ (t,x)

/-- Weak momentum equation on the open cylinder. Both integrations are
required to be defined. In particular Lean's default value for the
integral of a nonintegrable function cannot certify this predicate. -/
def Momentum (u : D.Path) (f : Force d) (p : D.Pressure a b) : Prop :=
  ∀ (i : Fin d) (φ : D.Test a b),
    (∀ᵐ t ∂timeMeasure a b, Integrable (tested u f i φ t) D.bulk) ∧
    Integrable (fun t => ∫ x, tested u f i φ t x ∂D.bulk) (timeMeasure a b) ∧
    (∫ t, ∫ x, tested u f i φ t x ∂D.bulk ∂timeMeasure a b) = p (dx i φ)

variable (D)

/-- Weak continuity in the ambient Hilbert space. -/
def WeakOn (u : D.Path) (a b : ℝ) : Prop :=
  ∀ y : D.Velocity, ContinuousOn (fun t => ⟪u t, y⟫) (Icc a b)

/-- L² in time in H¹, using the actual spatial weak derivatives. -/
def TimeH1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : ℝ → D.Bulk E) (g : ℝ → D.Derivs E) (a b : ℝ) : Prop :=
  MemLp u 2 (timeMeasure a b) ∧ MemLp g 2 (timeMeasure a b) ∧
    ∀ᵐ t ∂timeMeasure a b, D.HasGrad (u t) (g t)

/-- Work per unit time by an external body force. -/
def power (u : D.Path) (f : Force d) (t : ℝ) : ℝ :=
  ∫ x, ⟪f (t,x), u t x⟫ ∂D.bulk

/-- Twice the usual energy inequality. The viscosity is one. -/
def EnergyFrom (u : D.Path) (g : ℝ → D.Derivs (Point d)) (f : Force d) (s b : ℝ) : Prop :=
  ∀ t ∈ Icc s b,
    ‖u t‖^2 + 2 * (∫ r in Ioc s t, ‖g r‖^2) ≤
      ‖u s‖^2 + 2 * (∫ r in Ioc s t, D.power u f r)

/-- Leray–Hopf solution with a specified initial state, weak continuity,
zero Dirichlet trace, the momentum equation with pressure, and the energy
inequality from the initial time and almost every other starting time.
No uniqueness or global strong-solution hypothesis is made. -/
structure LerayHopf (x : D.Velocity) (f : Force d) (u : D.Path) (a b : ℝ) : Prop where
  initial : u a = x
  strong_initial : ContinuousWithinAt u (Icc a b) a
  weak : D.WeakOn u a b
  values : ∀ t ∈ Icc a b, u t ∈ D.H
  bounded : MemLp u ⊤ (timeMeasure a b)
  dirichlet : ∀ᵐ t ∂timeMeasure a b, u t ∈ D.V
  momentum : ∃ p : D.Pressure a b, Momentum u f p
  spatial_work : ∀ᵐ t ∂timeMeasure a b, Integrable (fun y => ⟪f (t,y), u t y⟫) D.bulk
  work : Integrable (D.power u f) (timeMeasure a b)
  energy : ∃ g : ℝ → D.Derivs (Point d), D.TimeH1 u g a b ∧
    D.EnergyFrom u g f a b ∧
    ∀ᵐ s ∂timeMeasure a b, D.EnergyFrom u g f s b

/-- Any free solution, including its particular continuation after a
possible loss of regularity. -/
def Free (u : D.Path) (a b : ℝ) : Prop := D.LerayHopf (u a) 0 u a b

/-- Weak trajectory for boundary control. No Leray–Hopf inequality is
imposed for unknown nonhomogeneous boundary data. -/
structure WeakControlled (Γ : Set (Point d)) (x : D.Velocity)
    (u : D.Path) (a b : ℝ) : Prop where
  initial : u a = x
  strong_initial : ContinuousWithinAt u (Icc a b) a
  weak : D.WeakOn u a b
  values : ∀ t ∈ Icc a b, u t ∈ D.L2Gamma Γ
  spatial : ∃ g : ℝ → D.Derivs (Point d), D.TimeH1 u g a b
  admissible : ∀ᵐ t ∂timeMeasure a b, u t ∈ D.VGamma Γ
  momentum : ∃ p : D.Pressure a b, Momentum u 0 p

/-- The time-dependent scalar trace belongs to L² in H^{1/2}. On a
smooth boundary we use the trace-space realization via H¹ liftings. -/
def TimeTraceHalf (g : ℝ → D.Wall ℝ) (a b : ℝ) : Prop :=
  MemLp g 2 (timeMeasure a b) ∧
    ∃ (v : ℝ → D.Bulk ℝ) (w : ℝ → D.Derivs ℝ),
      D.TimeH1 v w a b ∧ ∀ᵐ t ∂timeMeasure a b, D.HasTrace (v t) (g t)

/-- A normal control with zero total flux. No separate flux condition
on individual components of the patch or wall is imposed. -/
structure NormalControlled (Γ : Set (Point d)) (x : D.Velocity)
    (g : ℝ → D.Wall ℝ) (u : D.Path) (a b : ℝ) : Prop
    extends D.WeakControlled Γ x u a b where
  regular : D.TimeTraceHalf g a b
  off_patch : ∀ᵐ t ∂timeMeasure a b, D.OffPatchZero Γ (g t)
  flux : ∀ᵐ t ∂timeMeasure a b, Integrable (g t) D.surface ∧ (∫ y, g t y ∂D.surface) = 0
  normal : ∀ᵐ t ∂timeMeasure a b, ∃ h : D.Wall (Point d),
    D.HasTrace (u t) h ∧ ∀ᵐ y ∂D.surface, h y = g t y • D.normal y

end Domain
end
end NavierStokes
