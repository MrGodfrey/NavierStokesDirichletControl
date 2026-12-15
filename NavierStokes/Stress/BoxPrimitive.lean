module

public import NavierStokes.Stress.SmoothFrame
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating along one coordinate of the control box

The remaining coordinates, including time, are parameters. Replacing the
chosen coordinate twice discards the first replacement. Consequently a
primitive restricted to one fibre is an ordinary interval integral with
a moving right endpoint. Smoothness is obtained separately by pulling
the oriented integral back to the fixed interval from zero to one.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open Set MeasureTheory Smooth
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure BoxAxis (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  coord : E →L[ℝ] ℝ
  vec : E
  dual : coord vec = 1

def Axes.axis {I : Type*} [DecidableEq I] (a : Axes E I) (i : I) : BoxAxis E :=
  ⟨a.coord i, a.vec i, by simp [a.dual]⟩

namespace BoxAxis

variable (p : BoxAxis E)

def replace (x : E) (u : ℝ) : E := x + (u - p.coord x) • p.vec

@[simp] theorem coord_replace (x : E) (u : ℝ) : p.coord (p.replace x u) = u := by
  simp [replace, p.dual]

@[simp] theorem replace_self (x : E) : p.replace x (p.coord x) = x := by
  simp [replace]

@[simp] theorem replace_replace (x : E) (s t : ℝ) : p.replace (p.replace x s) t = p.replace x t := by
  rw [replace, coord_replace, replace, replace, add_assoc, ← add_smul,
    add_comm (s - p.coord x), sub_add_sub_cancel]

theorem transverse (l : E →L[ℝ] ℝ) (hl : l p.vec = 0) (x : E) (u : ℝ) :
    l (p.replace x u) = l x := by simp [replace, hl]

theorem replace_deriv (x : E) (u : ℝ) : HasDerivAt (p.replace x) p.vec u := by
  simpa only [one_smul] using!
    ((((hasDerivAt_id' u).sub_const (p.coord x)).smul_const p.vec).const_add x)

theorem fibre_deriv (f : Smooth E) (x : E) (u : ℝ) :
    HasDerivAt (fun t => ev (p.replace x t) f) (ev (p.replace x u) (D p.vec f)) u :=
  (diff f (p.replace x u)).hasFDerivAt.comp_hasDerivAt u (p.replace_deriv x u)

theorem fibre_cont (f : Smooth E) (x : E) : Continuous fun t => ev (p.replace x t) f :=
  continuous_iff_continuousAt.mpr fun t => (p.fibre_deriv f x t).continuousAt

theorem fibre_int (f : Smooth E) (x : E) (a b : ℝ) :
    IntervalIntegrable (fun t => ev (p.replace x t) f) volume a b :=
  (p.fibre_cont f x).intervalIntegrable _ _

theorem integral_smooth (a : ℝ) (t f : Smooth E) :
    ContDiff ℝ ∞ (fun x => ∫ u in a..t.val x, ev (p.replace x u) f) := by
  let F : E → ℝ → ℝ := fun x s => f.val (p.replace x ((t.val x - a) * s + a))
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    have ht := regular t
    have hf := regular f
    unfold Function.uncurry F replace
    fun_prop
  have hI : ContDiff ℝ ∞ (fun x => ∫ s in Ioc (0 : ℝ) 1, F x s) :=
    ContDiff.parametric_integral (f := F) isCompact_Icc Ioc_subset_Icc_self
      measure_Ioc_lt_top.ne hF
  have eq (x : E) : (∫ u in a..t.val x, ev (p.replace x u) f) =
      (t.val x - a) • ∫ s in Ioc (0 : ℝ) 1, F x s := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa only [mul_zero, zero_add, mul_one, sub_add_cancel] using!
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
        (fun u => ev (p.replace x u) f) (t.val x - a) a).symm
  simp_rw [eq]
  exact ((regular t).sub contDiff_const).smul hI

/-- The integral from a constant to a smooth variable endpoint. -/
def integrate (a : ℝ) (t : Smooth E) : Smooth E →ₗ[ℝ] Smooth E where
  toFun f := ⟨fun x => ∫ u in a..t.val x, ev (p.replace x u) f, p.integral_smooth a t f⟩
  map_add' f g := by
    apply Smooth.ext
    intro x
    rw [map_add]
    exact intervalIntegral.integral_add (p.fibre_int f x a (t.val x))
      (p.fibre_int g x a (t.val x))
  map_smul' c f := by
    apply Smooth.ext
    intro x
    exact intervalIntegral.integral_smul c (fun u => ev (p.replace x u) f)
      (a := a) (b := t.val x) (μ := volume)

def mass (a b : ℝ) : Smooth E →ₗ[ℝ] Smooth E := p.integrate a (const b)

def primitive (a : ℝ) : Smooth E →ₗ[ℝ] Smooth E :=
  p.integrate a ⟨p.coord, p.coord.contDiff (n := ∞)⟩

theorem ev_mass (a b : ℝ) (x : E) (f : Smooth E) :
    ev x (p.mass a b f) = ∫ u in a..b, ev (p.replace x u) f := rfl

theorem ev_primitive (a : ℝ) (x : E) (f : Smooth E) :
    ev x (p.primitive a f) = ∫ u in a..p.coord x, ev (p.replace x u) f := rfl

@[simp] theorem mass_replace (a b : ℝ) (x : E) (s : ℝ) (f : Smooth E) :
    ev (p.replace x s) (p.mass a b f) = ev x (p.mass a b f) := by
  simp only [ev_mass, replace_replace]

theorem primitive_replace (a : ℝ) (x : E) (s : ℝ) (f : Smooth E) :
    ev (p.replace x s) (p.primitive a f) = ∫ u in a..s, ev (p.replace x u) f := by
  simp only [ev_primitive, replace_replace, coord_replace]

theorem D_primitive (a : ℝ) (f : Smooth E) : D p.vec (p.primitive a f) = f := by
  apply Smooth.ext
  intro x
  have hd := p.fibre_deriv (p.primitive a f) x (p.coord x)
  simp only [primitive_replace, replace_self] at hd
  have hc := p.fibre_cont f x
  have he := intervalIntegral.integral_hasDerivAt_right (p.fibre_int f x a (p.coord x))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [replace_self] using hd.unique he

theorem mass_D (a b : ℝ) (x : E) (f : Smooth E) :
    ev x (p.mass a b (D p.vec f)) = ev (p.replace x b) f - ev (p.replace x a) f :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => p.fibre_deriv f x u)
    (p.fibre_int (D p.vec f) x a b)

end BoxAxis
end
end NavierStokes.Stress
