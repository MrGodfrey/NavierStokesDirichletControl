module

public import NavierStokes.Stress.WallPatch
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# From the local representation of annihilators to a finite cone of wall moments

The geometric input is a graph over a strict positive sign patch with smooth
normal components. The analytic input is the local representation of each
annihilating functional by a planar harmonic function on the *same* patch.
The proof uses the actual graph factor 1 / |n₃|. A separate wall identity
identifies the physical moments. Neither density nor a moment sign is assumed.
-/

@[expose] public section

namespace NavierStokes.Stress.External

noncomputable section

open Set MeasureTheory HarmonicJet
open scoped ContDiff RealInnerProductSpace

variable {D : Domain 3} {A V : Type*} [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace WallPatch

variable (P : WallPatch D)

def component (i : Fin 3) (x : Plane) := D.normal (P.graph x).val i

def density (x : Plane) := |P.component 2 x|⁻¹

def SmoothNormal : Prop := ∀ i, ContDiffOn ℝ ∞ (P.component i) P.U

theorem density_smooth (h : P.SmoothNormal) : ContDiffOn ℝ ∞ P.density P.U :=
  ((h 2).abs P.vertical).inv (fun x hx => abs_ne_zero.mpr (P.vertical x hx))

theorem density_pos (x : Plane) (hx : x ∈ P.U) : 0 < P.density x :=
  inv_pos.mpr (abs_pos.mpr (P.vertical x hx))

/-- The remaining local Neumann/Runge statement. The gradient version
automatically tests a functional that kills constants. -/
def LocalRepresentation (T : A →ₗ[ℝ] WallGradient (Boundary D)) : Prop :=
  ∀ l : WallGradient (Boundary D) →L[ℝ] ℝ, (∀ a, l (T a) = 0) →
    ∃ d, HarmonicOnPatch d P.U ∧
      ∀ (ψ : Scalar) (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ P.U),
        l (P.grad ψ h hc ht) =
          -(∫ x, P.density x * ψ x * normalTrace (P.component 0) (P.component 1) d x)

theorem approximable_trace (T : A →ₗ[ℝ] WallGradient (Boundary D))
    (hn : P.SmoothNormal) (hl : P.LocalRepresentation T) :
    ∃ (ψ : Scalar) (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ P.U),
      (∃ x ∈ P.U, ψ x ≠ 0) ∧ P.grad ψ h hc ht ∈ closure (Set.range T) := by
  obtain ⟨ψ, h, hc, ht, nz, he⟩ :=
    exists_weighted_test P.ho P.hne (hn 0) (hn 1) (P.density_smooth hn)
  refine ⟨ψ, h, hc, ht, nz, closure_of_dual T _ ?_⟩
  intro l hz
  obtain ⟨d, hd, hrep⟩ := hl l hz
  rw [hrep ψ h hc ht, he d hd, neg_zero]

theorem negative_control (T : A →ₗ[ℝ] WallGradient (Boundary D))
    (hn : P.SmoothNormal) (hl : P.LocalRepresentation T)
    (k : C(Boundary D, ℝ)) (hk : ∀ x ∈ P.U, 0 < k (P.graph x)) :
    ∃ a, wallMoment (area D) k (T a) < 0 := by
  obtain ⟨ψ, h, hc, ht, nz, hcl⟩ := P.approximable_trace T hn hl
  exact negative_of_closure _ _ _ _ hcl (P.grad_neg k hk h hc ht nz)

end WallPatch

/-- The normal component of the rigid velocity. -/
def normalSpeed (D : Domain 3) (K : C(Point 3, Point 3)) : C(Boundary D, ℝ) where
  toFun y := ⟪D.normal y.val, K y.val⟫
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp D.normal_continuousOn).inner
    (𝕜 := ℝ) (K.continuous.comp continuous_subtype_val)

variable (D) (K : V → C(Point 3, Point 3))

def tangentMotions : Set V := {v | ∀ y, normalSpeed D (K v) y = 0}

def momentSpace : Submodule ℝ (V →L[ℝ] ℝ) where
  carrier := {m | ∀ v ∈ tangentMotions D K, m v = 0}
  add_mem' := by
    intro m n hm hn v hv
    simp [hm v hv, hn v hv]
  zero_mem' := by simp
  smul_mem' := by
    intro r m hm v hv
    simp [hm v hv]

variable (T : A →ₗ[ℝ] WallGradient (Boundary D)) (w : A → V →L[ℝ] ℝ)

def WallIdentity : Prop :=
  ∀ a v, w a v = wallMoment (area D) (normalSpeed D (K v)) (T a)

def wallVector (hw : WallIdentity D K T w) (a : A) : momentSpace D K :=
  ⟨w a, by
    intro v hv
    rw [hw a v, wallMoment]
    have he : ∀ y, normalSpeed D (K v) y = 0 := hv
    simp [he]⟩

theorem wall_cone_data [FiniteDimensional ℝ V] (hw : WallIdentity D K T w)
    (patch : ∀ v ∉ tangentMotions D K, ∃ P : WallPatch D,
      P.SmoothNormal ∧ P.LocalRepresentation T ∧
      ∀ x ∈ P.U, 0 < normalSpeed D (K v) (P.graph x)) :
    ∃ s : Finset A,
      let F := synthesis (fun i : ↥s => wallVector D K T w hw i.val)
      (∀ x : momentSpace D K, ∃ a : ↥s → ℝ, (∀ i, 0 ≤ a i) ∧ F a = x) ∧
      (∃ R : momentSpace D K →L[ℝ] (↥s → ℝ), ∀ x, F (R x) = x) ∧
      (∃ c : ↥s → ℝ, F c = 0 ∧ ∀ i, 1 ≤ c i) := by
  apply finite_moment_data (momentSpace D K) (tangentMotions D K)
    (fun m => m.property) (wallVector D K T w hw)
  intro v hv
  obtain ⟨P, hn, hl, hk⟩ := patch v hv
  obtain ⟨a, ha⟩ := P.negative_control T hn hl _ hk
  exact ⟨a, (hw a v).symm ▸ ha⟩

end
end NavierStokes.Stress.External
