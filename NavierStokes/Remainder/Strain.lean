module

public import NavierStokes.Remainder.Matrix
public import NavierStokes.Remainder.Symmetrize
public import NavierStokes.Remainder.Rapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a matrix primitive to a differentiable family of symmetric L² operators -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


local instance compactClosure (D : Domain d) : CompactSpace (closure D.carrier) :=
  isCompact_iff_compactSpace.mp D.compact_closure

variable {P : ℝ → Point d → SpatialEnd d} {A : Point d → SpatialEnd d}

def strain (D : Domain d) : C(closure D.carrier,SpatialEnd d) →L[ℝ] D.Velocity →L[ℝ] D.Velocity :=
  selfPart ∘L D.matrixCoeff

def strainOf (D : Domain d) (ha : Continuous A) :=
  strain D ⟨fun x => A x,ha.comp continuous_subtype_val⟩

def strainPath (D : Domain d) (hp : ContDiff ℝ ∞ P.uncurry) : ℝ → D.Velocity →L[ℝ] D.Velocity :=
  strain D ∘ Potential.slice (closure D.carrier) hp

theorem strain_bound (hM : 0 ≤ M) (F : C(closure D.carrier,SpatialEnd d))
    (h : ∀ x (hx : x ∈ D.carrier), ‖F ⟨x,subset_closure hx⟩‖ ≤ M) :
    ‖strain D F‖ ≤ M :=
  (selfPart_norm _).trans (D.matrixCoeff_bound hM F h)

theorem strainOf_ae (ha : Continuous A) (u : D.Velocity) :
    ∃ q : D.Velocity, ⟪strainOf D ha u,u⟫ = ⟪q,u⟫ ∧
      ⇑q =ᵐ[D.bulk] fun x => A x (u x) := by
  let F : C(closure D.carrier,SpatialEnd d) := ⟨fun x => A x,ha.comp continuous_subtype_val⟩
  refine ⟨D.matrixCoeff F u,selfPart_work _ _,(D.matrixCoeff_ae F u).trans ?_⟩
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [D.matrixCoeffExt_eq _ hx]
  rfl

theorem strainPath_ac (hp : ContDiff ℝ ∞ P.uncurry) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (strainPath D hp) a b := by
  have hc := (strain D).contDiff.comp (Potential.slice_smooth (K := closure D.carrier) hp)
  exact (hc.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).contDiffOn.absolutelyContinuousOnInterval

theorem strainPath_deriv (hp : ContDiff ℝ ∞ P.uncurry) (ha : Continuous A) (hM : 0 ≤ M)
    (h : ∀ x ∈ D.carrier, ‖deriv (fun s => P s x) t - (δ^2)⁻¹ • A x‖ ≤ M) :
    ∃ R : D.Velocity →L[ℝ] D.Velocity, ‖R‖ ≤ M ∧
      HasDerivAt (strainPath D hp) (R + (δ^2)⁻¹ • strainOf D ha) t := by
  let F : C(closure D.carrier,SpatialEnd d) := ⟨fun x => A x,ha.comp continuous_subtype_val⟩
  let Q := Potential.slice (closure D.carrier) hp
  have hQ : HasDerivAt Q (deriv Q t) t :=
    ((Potential.slice_smooth hp).differentiable (by simp) t).hasDerivAt
  refine ⟨strain D (deriv Q t - (δ^2)⁻¹ • F),strain_bound hM _ ?_,?_⟩
  · intro x hx
    let z : closure D.carrier := ⟨x,subset_closure hx⟩
    have he := ((ContinuousMap.evalCLM ℝ (M := SpatialEnd d) z).hasFDerivAt.comp_hasDerivAt t hQ).deriv
    change deriv (fun s => P s x) t = (deriv Q t) z at he
    have hx' := h x hx
    rw [he] at hx'
    exact hx'
  · change HasDerivAt (strain D ∘ Q)
      (strain D (deriv Q t - (δ^2)⁻¹ • F) + (δ^2)⁻¹ • strain D F) t
    rw [map_sub,map_smul,sub_add_cancel]
    exact (strain D).hasFDerivAt.comp_hasDerivAt _ hQ

end NavierStokes.Remainder
