module

public import NavierStokes.Energy.PhysicalStage
public import NavierStokes.Energy.GalerkinWeak
public import NavierStokes.Spaces.ConvectionSkew

/-!
# Finite-dimensional dynamics for a trilinear convection form

Viscosity multiplies the Dirichlet form, not the full graph scalar product.
The linear mass correction exactly removes the zeroth-order part of the graph.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} (D : Domain d)

/-- Energy-continuous trilinear form, ordered as advector, advected field, test. -/
abbrev VForm := D.VGraph →L[ℝ] D.VGraph →L[ℝ] D.VDual

def advectiveDrift (T : D.VForm) : D.VGraph →L[ℝ] D.VGraph →L[ℝ] D.VGraph :=
  ((ContinuousLinearMap.compL ℝ D.VGraph D.VDual D.VGraph) (-D.VRiesz)).comp T

theorem advectiveDrift_test (T : D.VForm) (x y z : D.VGraph) :
    ⟪z, D.advectiveDrift T x y⟫ = -T x y z := by
  change ⟪z, -(D.VRiesz (T x y))⟫ = _
  rw [inner_neg_right, D.VRiesz_test]

variable {a b : ℝ} {f : ℝ → D.VDual}

private theorem isometry_L2 {U E : Type*} [NormedAddCommGroup U] [NormedAddCommGroup E]
    (L : U → E) (hl : Continuous L) (hn : ∀ x, ‖L x‖ = ‖x‖)
    {μ : Measure ℝ} {g : ℝ → U} (hg : MemLp g 2 μ) : MemLp (fun t => L (g t)) 2 μ :=
  hg.of_le (hl.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => (hn (g t)).le)

theorem VRiesz_L2 {μ : Measure ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun t => D.VRiesz (f t)) 2 μ :=
  isometry_L2 (U := D.VDual) (E := D.VGraph) D.VRiesz D.VRiesz.continuous D.VRiesz_norm hf

/-- Concrete ODE and uniqueness on the physical finite stage. -/
def freePlan (hd : d = 2 ∨ d = 3) (hab : a ≤ b) (ν : ℝ)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) (n : ℕ) (y : D.Velocity) :
    WeakStage (V := D.VGraph) (W := D.trial n) (D.trialLift n)
      (fun v w => ⟪v.val.snd, w.val.snd⟫) (fun u v w => D.trilinear hd u v w)
      (fun t x => f t x) a b ν (D.trialDatum n y) :=
  D.spectral.weakStage D.massInclusion (fun v w => ⟪v.val.snd, w.val.snd⟫)
    D.VGraph_inner (D.advectiveDrift (D.trilinear hd))
    (fun u v w => D.trilinear hd u v w) (D.advectiveDrift_test (D.trilinear hd))
    (fun u => D.trilinear_diag hd u u)
    (fun t => D.VRiesz (f t)) (fun t x => f t x) (fun t x => D.VRiesz_test (f t) x)
    hab (D.VRiesz_L2 hf) ν n y

/-- Weak formulation on the physical stage. -/
structure SolvesFree (hd : d = 2 ∨ d = 3) (ν : ℝ) (f : ℝ → D.VDual) (a b : ℝ)
    (y : D.Velocity) (n : ℕ) (u : ℝ → D.trial n) : Prop where
  initial : u a = D.trialDatum n y
  ac : AbsolutelyContinuousOnInterval u a b
  diff : ∀ᵐ t, t ∈ Icc a b → HasDerivAt u (deriv u t) t
  deriv_L2 : MemLp (deriv u) 2 (volume.restrict (Icc a b))
  test : ∀ᵐ t, t ∈ Icc a b → ∀ z : D.trial n,
    HasDerivAt (fun s => ⟪z, u s⟫)
      (-ν * ⟪(D.trialLift n z).val.snd, (D.trialLift n (u t)).val.snd⟫ -
        D.trilinear hd (D.trialLift n (u t)) (D.trialLift n (u t)) (D.trialLift n z) +
        f t (D.trialLift n z)) t

theorem solveFree (hd : d = 2 ∨ d = 3) (hab : a ≤ b) (ν : ℝ)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) (n : ℕ) (y : D.Velocity) :
    ∃ u, D.SolvesFree hd ν f a b y n u := by
  let r := D.freePlan hd hab ν hf n y
  obtain ⟨u, hu, _⟩ := r.solve
  refine ⟨u, hu.initial, hu.ac, ?_, r.deriv u hu, r.test u hu⟩
  filter_upwards [hu.deriv] with t ht hm
  exact (ht (Icc_subset_uIcc hm)).differentiableAt.hasDerivAt

end NavierStokes.Domain
