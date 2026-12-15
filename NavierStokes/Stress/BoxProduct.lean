module

public import NavierStokes.Stress.BoxFubini

/-!
# Products of coordinate projections and iterated spatial integrals

The list is ordered from outermost to innermost integral. The projections
factor as the product of the unit bumps times the unweighted iterated
integral. In particular, the mass in the sequel is the latter integral.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open Smooth

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq I]

/-- A collection of axes with a common rectangular support K. -/
structure BoxSystem (E I : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq I] where
  a : Axes E I
  w : I → BoxWindow
  K : Set E
  fits : ∀ i, (a.axis i).Fits (w i) K

namespace BoxSystem

variable (s : BoxSystem E I)

def d (i : I) : BoxField s.K →ₗ[ℝ] BoxField s.K :=
  (s.a.axis i).restrictedD s.K

def P (i : I) : BoxField s.K →ₗ[ℝ] BoxField s.K :=
  (s.fits i).projection

def T (i : I) : BoxField s.K →ₗ[ℝ] BoxField s.K :=
  (s.fits i).primitive

theorem fundamental (i : I) (f : BoxField s.K) : s.d i (s.T i f) = f - s.P i f :=
  (s.fits i).fundamental f

theorem d_comm (i j : I) (f : BoxField s.K) : s.d i (s.d j f) = s.d j (s.d i f) :=
  BoxAxis.restrictedD_comm _ _ _ _

theorem P_comm (i j : I) (f : BoxField s.K) : s.P i (s.P j f) = s.P j (s.P i f) :=
  Subtype.ext (s.a.P_comm s.w i j f.val)

theorem P_d (i : I) (f : BoxField s.K) : s.P i (s.d i f) = 0 := by
  apply Subtype.ext
  change (s.a.axis i).P (s.w i) (D (s.a.axis i).vec f.val) = 0
  rw [BoxAxis.P_apply, (s.fits i).mass_D_zero (f := f.val) f.property, mul_zero]

def integrate (i : I) : Smooth E →ₗ[ℝ] Smooth E :=
  (s.a.axis i).mass (s.w i).lo (s.w i).hi

def raw : List I → Smooth E →ₗ[ℝ] Smooth E
  | [] => LinearMap.id
  | i :: is => (s.integrate i).comp (raw is)

def project : List I → BoxField s.K →ₗ[ℝ] BoxField s.K
  | [] => LinearMap.id
  | i :: is => (s.P i).comp (project is)

def weight : List I → Smooth E
  | [] => 1
  | i :: is => (s.a.axis i).bump (s.w i) * weight is

theorem transverse {i j : I} (h : i ≠ j) : (s.a.axis j).coord (s.a.axis i).vec = 0 := by
  change s.a.coord j (s.a.vec i) = 0
  simp [s.a.dual, h]

theorem weight_transverse {i : I} {is : List I} (h : i ∉ is) (x : E) (u : ℝ) :
    ev ((s.a.axis i).replace x u) (s.weight is) = ev x (s.weight is) := by
  induction is with
  | nil => simp [weight]
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at h
    rw [weight, map_mul, map_mul, ih h.2, BoxAxis.ev_bump, BoxAxis.ev_bump,
      (s.a.axis i).transverse _ (s.transverse h.1)]

theorem integrate_weight {i : I} {is : List I} (h : i ∉ is) (f : Smooth E) :
    s.integrate i (s.weight is * f) = s.weight is * s.integrate i f := by
  apply Smooth.ext
  intro x
  simp only [integrate, BoxAxis.ev_mass, map_mul, s.weight_transverse h,
    intervalIntegral.integral_const_mul]

theorem project_factor {is : List I} (h : is.Nodup) (f : BoxField s.K) :
    (s.project is f).val = s.weight is * s.raw is f.val := by
  induction is with
  | nil => simp [project, weight, raw]
  | cons i js ih =>
    obtain ⟨hi, hj⟩ := List.nodup_cons.mp h
    change (s.a.axis i).bump (s.w i) * s.integrate i (s.project js f).val =
      ((s.a.axis i).bump (s.w i) * s.weight js) * s.integrate i (s.raw js f.val)
    rw [ih hj, s.integrate_weight hi, mul_assoc]

theorem integrate_P_transverse {i j : I} (h : i ≠ j) (f : Smooth E) :
    s.integrate i ((s.a.axis j).P (s.w j) f) =
      (s.a.axis j).P (s.w j) (s.integrate i f) := by
  unfold integrate
  rw [BoxAxis.mass_P_transverse _ _ _ _ (s.transverse h),
    BoxAxis.mass_comm _ _ _ _ (s.transverse (Ne.symm h)) (s.transverse h),
    BoxAxis.P_apply]

theorem raw_P_transverse {j : I} {is : List I} (h : j ∉ is) (f : Smooth E) :
    s.raw is ((s.a.axis j).P (s.w j) f) = (s.a.axis j).P (s.w j) (s.raw is f) := by
  induction is with
  | nil => rfl
  | cons i js ih =>
    simp only [List.mem_cons, not_or] at h
    rw [raw, LinearMap.comp_apply, ih h.2, s.integrate_P_transverse (Ne.symm h.1)]
    rfl

theorem raw_P {j : I} {is : List I} (h : j ∈ is) (f : BoxField s.K) :
    s.raw is (s.P j f).val = s.raw is f.val := by
  induction is with
  | nil => simp at h
  | cons i js ih =>
    rw [raw, LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hj : j ∈ js
    · rw [ih hj]
    obtain rfl := (List.mem_cons.mp h).resolve_right hj
    change s.integrate j (s.raw js ((s.a.axis j).P (s.w j) f.val)) = _
    rw [s.raw_P_transverse hj]
    exact BoxAxis.mass_P _ _ _

theorem raw_project_of_subset {is js : List I} (h : js ⊆ is) (f : BoxField s.K) :
    s.raw is (s.project js f).val = s.raw is f.val := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [project, LinearMap.comp_apply, s.raw_P (h (List.mem_cons_self ..))]
    exact ih fun _ hk => h (List.mem_cons_of_mem _ hk)

theorem raw_project (is : List I) (f : BoxField s.K) :
    s.raw is (s.project is f).val = s.raw is f.val :=
  s.raw_project_of_subset (fun _ h => h) _

end BoxSystem
end
end NavierStokes.Stress
