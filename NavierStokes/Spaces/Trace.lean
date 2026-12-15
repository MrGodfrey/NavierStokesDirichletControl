module

public import NavierStokes.Spaces.Sobolev
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Zero boundary data, traces, and admissible velocities

Traces use closure of the smooth restriction graph in the strong
H¹ × L²(boundary) topology. An L² representative in the bulk is never
evaluated as a boundary datum. The zero-boundary condition uses closure
of compactly supported smooth jets *inside* the domain. The admissible
initial space is defined with the larger, unrestricted trace class.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Domain

noncomputable section

variable {d : ℕ} (D : Domain d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Surface measure on the wall. Mathlib uses diameter powers without the
Euclidean unit-ball factor. The plane area factor is π/4 in dimension three,
and curve length has factor one in dimension two. -/
def surface : Measure (Point d) :=
  (if d = 3 then ENNReal.ofReal (Real.pi / 4) else 1) •
    (Measure.hausdorffMeasure ((d : ℝ) - 1)).restrict (frontier D.carrier)

/-- Boundary values are *separate* L² classes on the surface. -/
abbrev Wall (E : Type*) [NormedAddCommGroup E] := Lp E 2 D.surface

theorem ae_boundary : ∀ᵐ x ∂D.surface, x ∈ frontier D.carrier :=
  Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _

/-- Both parts of the jet are identified only almost everywhere in D. -/
def Represents (x : D.Jet E) (f : Point d → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ⇑x.fst =ᵐ[D.bulk] f ∧
    ∀ i, ⇑(x.snd i) =ᵐ[D.bulk] (fun y => fderiv ℝ f y (axis i))

def compactJets (D : Domain d) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (D.Jet E) :=
  {x | ∃ f : Point d → E, D.Represents x f ∧ HasCompactSupport f ∧ tsupport f ⊆ D.carrier}

/-- Restrict the *smooth function* to obtain the second component. -/
def traceJets (D : Domain d) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (D.Jet E × D.Wall E) :=
  {p | ∃ f : Point d → E, D.Represents p.1 f ∧ ⇑p.2 =ᵐ[D.surface] f}


def H10 (u : D.Bulk E) : Prop :=
  ∃ g, D.HasGrad u g ∧ WithLp.toLp 2 (u,g) ∈ closure (D.compactJets E)

def HasTrace (u : D.Bulk E) (h : D.Wall E) : Prop :=
  ∃ g, D.HasGrad u g ∧ (WithLp.toLp 2 (u,g), h) ∈ closure (D.traceJets E)

theorem zero_mem_compactJets : (0 : D.Jet E) ∈ D.compactJets E := by
  refine ⟨0, ⟨contDiff_zero_fun, Lp.coeFn_zero _ _ _, ?_⟩, .zero, by simp⟩
  intro i
  filter_upwards [Lp.coeFn_zero E 2 D.bulk] with x hx
  change (0 : D.Bulk E) x = _
  rw [hx]
  simp

theorem h10_zero : D.H10 (0 : D.Bulk E) :=
  ⟨0, D.hasGrad_zero, subset_closure D.zero_mem_compactJets⟩

theorem compactJets_zero_trace {x : D.Jet E} (hx : x ∈ D.compactJets E) :
    (x, 0) ∈ D.traceJets E := by
  obtain ⟨f, rep, _, supp⟩ := hx
  refine ⟨f, rep, (Lp.coeFn_zero _ _ _).trans ?_⟩
  filter_upwards [D.ae_boundary] with y hy
  have h : y ∉ tsupport f := by
    intro h
    exact hy.2 (D.isOpen.interior_eq.symm ▸ supp h)
  exact (image_eq_zero_of_notMem_tsupport h).symm

variable {D}

theorem H10.zero_trace {u : D.Bulk E} (hu : D.H10 u) : D.HasTrace u 0 := by
  obtain ⟨g, hg, h⟩ := hu
  let F : D.Jet E → D.Jet E × D.Wall E := fun x => (x, 0)
  have hc : Continuous F := continuous_id.prodMk continuous_const
  have H : F (WithLp.toLp 2 (u,g)) ∈ closure (F '' (D.compactJets E)) :=
    mem_closure_image hc.continuousAt h
  refine ⟨g, hg, closure_mono ?_ H⟩
  rintro _ ⟨x, hx, rfl⟩
  exact D.compactJets_zero_trace hx

theorem HasTrace.h1 {u : D.Bulk E} {h : D.Wall E} (hu : D.HasTrace u h) : D.H1 u := by
  obtain ⟨g, hg, _⟩ := hu
  exact ⟨g, hg⟩

variable (D)

/-- Gradients of smooth compactly supported scalar functions with support
in the ambient set W, restricted to D. -/
def testGradients (W : Set (Point d)) : Set D.Velocity :=
  {g | ∃ φ : Point d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ W ∧ ⇑g =ᵐ[D.bulk] gradient φ}

/-- Annihilator of the indicated family of test gradients. -/
def solenoidal (W : Set (Point d)) : Submodule ℝ D.Velocity :=
  (Submodule.span ℝ (D.testGradients W)).orthogonal

/-- Zero distributional divergence, imposing no restriction on normal flux. -/
def DivFree (u : D.Velocity) : Prop := u ∈ D.solenoidal D.carrier

/-- Testing also against ambient gradients meeting the boundary encodes
the weak zero normal trace together with zero distributional divergence. -/
def H : Set D.Velocity := D.solenoidal univ

/-- Solenoidal H¹ fields with zero Dirichlet trace. -/
def V : Set D.Velocity := {u | u ∈ D.H ∧ D.H10 u}

/-- Vanishing almost everywhere outside the specified patch. -/
def OffPatchZero (Γ : Set (Point d)) (h : D.Wall E) : Prop :=
  ∀ᵐ x ∂D.surface, x ∉ Γ → h x = 0

/-- All components of the trace are allowed on the patch. -/
def VGamma (Γ : Set (Point d)) : Set D.Velocity :=
  {u | D.DivFree u ∧ ∃ h, D.HasTrace u h ∧ D.OffPatchZero Γ h}

/-- Only the normal component may be nonzero. -/
def VNormal (Γ : Set (Point d)) : Set D.Velocity :=
  {u | D.DivFree u ∧ ∃ h, D.HasTrace u h ∧ D.OffPatchZero Γ h ∧
    ∀ᵐ x ∂D.surface, h x = ⟪h x, D.normal x⟫ • D.normal x}

/-- The first closure in the paper's definition, before the density lemma. -/
def L2Gamma (Γ : Set (Point d)) : Set D.Velocity := closure (D.VGamma Γ)

theorem isClosed_H : IsClosed D.H := (Submodule.span ℝ (D.testGradients univ)).isClosed_orthogonal

theorem divFree_of_mem_H {u : D.Velocity} (hu : u ∈ D.H) : D.DivFree u := by
  have h : D.testGradients D.carrier ⊆ D.testGradients univ := by
    rintro _ ⟨φ, hd, hc, _, he⟩
    exact ⟨φ, hd, hc, subset_univ _, he⟩
  exact Submodule.orthogonal_le (Submodule.span_mono h) hu

theorem zero_mem_V : (0 : D.Velocity) ∈ D.V :=
  ⟨(D.solenoidal univ).zero_mem, D.h10_zero⟩

theorem V_subset_VNormal (Γ : Set (Point d)) : D.V ⊆ D.VNormal Γ := by
  rintro u ⟨h, hu⟩
  refine ⟨D.divFree_of_mem_H h, 0, hu.zero_trace, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero (Point d) 2 D.surface] with x hx
    exact fun _ => hx
  · filter_upwards [Lp.coeFn_zero (Point d) 2 D.surface] with x hx
    have he : (0 : D.Wall (Point d)) x = 0 := hx
    rw [he, inner_zero_left, zero_smul]

theorem VNormal_subset_VGamma (Γ : Set (Point d)) : D.VNormal Γ ⊆ D.VGamma Γ := by
  rintro u ⟨h, w, hw, hz, _⟩
  exact ⟨h, w, hw, hz⟩

theorem VNormal_subset_L2Gamma (Γ : Set (Point d)) : D.VNormal Γ ⊆ D.L2Gamma Γ :=
  (D.VNormal_subset_VGamma Γ).trans subset_closure

theorem zero_mem_L2Gamma (Γ : Set (Point d)) : (0 : D.Velocity) ∈ D.L2Gamma Γ :=
  D.VNormal_subset_L2Gamma Γ (D.V_subset_VNormal Γ D.zero_mem_V)

theorem closure_V_subset_H : closure D.V ⊆ D.H :=
  closure_minimal (fun _ h => h.1) D.isClosed_H

end
end NavierStokes.Domain
