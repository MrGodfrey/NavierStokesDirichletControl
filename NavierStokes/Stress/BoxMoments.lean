module

public import NavierStokes.Stress.BoxProduct

/-!
# The actual mass and moments on smooth fields in one fixed box

The codomain of mass is the range of the unweighted integral. This keeps
the time support and any other untouched variables. Its lift multiplies
by the spatial product of normalized bumps. For a coordinate included
in the integral, the integral of a derivative in that direction vanishes.
The product rule gives integration by parts with a linear coordinate.
-/

@[expose] public section

namespace NavierStokes.Stress.BoxSystem

noncomputable section

open Smooth
open scoped ContDiff

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq I]
variable (s : BoxSystem E I) (is : List I)

def integrateBox : BoxField s.K →ₗ[ℝ] Smooth E :=
  (s.raw is).domRestrict (supportedFields s.K)

abbrev MassSpace := ↥(s.integrateBox is).range

def mass : BoxField s.K →ₗ[ℝ] s.MassSpace is := (s.integrateBox is).rangeRestrict

theorem mass_val (f : BoxField s.K) : (s.mass is f).val = s.raw is f.val := rfl

def lift (h : is.Nodup) : s.MassSpace is →ₗ[ℝ] BoxField s.K :=
  (LinearMap.mul ℝ (Smooth E) (s.weight is)).restrict (by
    intro F hF
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hF
    change s.weight is * s.raw is f.val ∈ supportedFields s.K
    rw [← s.project_factor h]
    exact (s.project is f).property)

theorem lift_mass (h : is.Nodup) (f : BoxField s.K) :
    s.lift is h (s.mass is f) = s.project is f :=
  Subtype.ext (s.project_factor h f).symm

theorem mass_lift (h : is.Nodup) (F : s.MassSpace is) :
    s.mass is (s.lift is h F) = F := by
  obtain ⟨F, hF⟩ := F
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hF
  change s.mass is (s.lift is h (s.mass is f)) = s.mass is f
  rw [s.lift_mass]
  exact Subtype.ext (s.raw_project is f)

theorem mass_d {j : I} (hj : j ∈ is) (f : BoxField s.K) :
    s.mass is (s.d j f) = 0 := by
  apply Subtype.ext
  rw [mass_val, ← s.raw_P hj, s.P_d]
  exact map_zero _

def position (i : I) : Smooth E :=
  ⟨s.a.coord i, (s.a.coord i).contDiff (n := ∞)⟩

def X (i : I) : BoxField s.K →ₗ[ℝ] BoxField s.K :=
  (LinearMap.mul ℝ (Smooth E) (s.position i)).restrict (by
    intro f hf
    exact (tsupport_mul_subset_right (f := (s.position i).val) (g := f.val)).trans hf)

theorem position_derivative (i j : I) :
    D (s.a.vec j) (s.position i) = if i = j then 1 else 0 := by
  apply Smooth.ext
  intro x
  change fderiv ℝ (s.a.coord i) x (s.a.vec j) = _
  rw [ContinuousLinearMap.fderiv, s.a.dual]
  simp [apply_ite (ev x), eq_comm]

theorem d_X (i j : I) (f : BoxField s.K) :
    s.d j (s.X i f) = s.X i (s.d j f) + if i = j then f else 0 := by
  apply Subtype.ext
  change D (s.a.vec j) (s.position i * f.val) =
    s.position i * D (s.a.vec j) f.val + (if i = j then f else 0).val
  rw [D_mul, position_derivative, add_comm]
  split <;> simp

def moment (i : I) : BoxField s.K →ₗ[ℝ] s.MassSpace is :=
  (s.mass is).comp (s.X i)

theorem moment_val (i : I) (f : BoxField s.K) :
    (s.moment is i f).val = s.raw is (s.position i * f.val) := rfl

theorem parts (i j : I) (hj : j ∈ is) (f : BoxField s.K) :
    s.moment is i (s.d j f) = if i = j then -s.mass is f else 0 := by
  have h := s.mass_d is hj (s.X i f)
  rw [s.d_X, map_add] at h
  change s.mass is (s.X i (s.d j f)) = _
  split
  · rename_i he
    rw [ite_eq_left he] at h
    apply Subtype.ext
    change (s.mass is (s.X i (s.d j f))).val = -(s.mass is f).val
    exact eq_neg_iff_add_eq_zero.mpr (congrArg Subtype.val h)
  · rename_i he
    rw [ite_eq_right he, map_zero, add_zero] at h
    exact h

end
end NavierStokes.Stress.BoxSystem
