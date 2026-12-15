module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth scalar fields for the compact stress construction

Work on the ambient spacetime. Only constant spatial directions are
differentiated in the potential. All fields, including the coefficients
of the remainder, are smooth in every variable.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def smoothAlgebra (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subalgebra ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  mul_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.mul hg
  algebraMap_mem' r := show ContDiff ℝ ∞ (fun _ : E => r) from contDiff_const

abbrev Smooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ↥(smoothAlgebra E)

namespace Smooth

theorem regular (f : Smooth E) : ContDiff ℝ ∞ f.val := f.property

theorem diff (f : Smooth E) (x : E) : DifferentiableAt ℝ f.val x :=
  (regular f).differentiable (by simp) x

def ev (x : E) : Smooth E →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : E => ℝ) x).comp (smoothAlgebra E).val

theorem ext {a b : Smooth E} (h : ∀ x, ev x a = ev x b) : a = b :=
  Subtype.ext (funext h)

def const (r : ℝ) : Smooth E := algebraMap ℝ (Smooth E) r

@[simp] theorem ev_const (x : E) (r : ℝ) : ev x (const r) = r := rfl

theorem const_mul (r : ℝ) (a : Smooth E) : const r * a = r • a := by
  exact (Algebra.smul_def r a).symm

theorem const_inv (N : ℝ) (hN : 1 ≤ N) : const N⁻¹ * const N = (1 : Smooth E) := by
  apply ext
  intro x
  rw [map_mul, ev_const, ev_const, map_one, inv_mul_cancel₀ (zero_lt_one.trans_le hN).ne']

/-- Fréchet derivative evaluated on a constant vector. -/
def D (u : E) : Smooth E →ₗ[ℝ] Smooth E where
  toFun f := ⟨fun x => fderiv ℝ f.val x u,
    ((regular f).fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := u))⟩
  map_add' f g := by
    refine Subtype.ext (funext fun x => ?_)
    change fderiv ℝ (f.val + g.val) x u = fderiv ℝ f.val x u + fderiv ℝ g.val x u
    rw [fderiv_add (diff f x) (diff g x)]
    rfl
  map_smul' r f := by
    refine Subtype.ext (funext fun x => ?_)
    change fderiv ℝ (r • f.val) x u = r • (fderiv ℝ f.val x u)
    rw [fderiv_const_smul (diff f x)]
    rfl

theorem D_apply (u : E) (f : Smooth E) (x : E) :
    ev x (D u f) = fderiv ℝ f.val x u := rfl

theorem D_const (u : E) (r : ℝ) : D u (const r) = 0 := by
  apply ext
  intro x
  change fderiv ℝ (fun _ : E => r) x u = 0
  simp

theorem D_mul (u : E) (a b : Smooth E) : D u (a * b) = D u a * b + a * D u b := by
  apply ext
  intro x
  change fderiv ℝ (a.val * b.val) x u =
    fderiv ℝ a.val x u * b.val x + a.val x * fderiv ℝ b.val x u
  rw [fderiv_mul (diff a x) (diff b x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [add_comm, mul_comm (b.val x)]

theorem D_D_apply (u v : E) (f : Smooth E) (x : E) :
    ev x (D u (D v f)) = fderiv ℝ (fderiv ℝ f.val) x u v := by
  have h := ((regular f).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  change fderiv ℝ (fun y => fderiv ℝ f.val y v) x u = _
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

theorem D_comm (u v : E) (f : Smooth E) : D u (D v f) = D v (D u f) := by
  apply ext
  intro x
  rw [D_D_apply, D_D_apply]
  exact ((regular f).contDiffAt.isSymmSndFDerivAt (by simp)).eq u v

theorem tsupport_D (u : E) (f : Smooth E) : tsupport (D u f).val ⊆ tsupport f.val :=
  tsupport_fderiv_apply_subset ℝ u

def cos (f : Smooth E) : Smooth E := ⟨fun x => Real.cos (f.val x), (regular f).cos⟩

def sin (f : Smooth E) : Smooth E := ⟨fun x => Real.sin (f.val x), (regular f).sin⟩

theorem circle (f : Smooth E) : cos f ^ 2 + sin f ^ 2 = 1 := by
  apply ext
  intro x
  rw [map_add, map_pow, map_pow, map_one, add_comm]
  exact Real.sin_sq_add_cos_sq (f.val x)

theorem D_cos (u : E) (f : Smooth E) : D u (cos f) = -(D u f * sin f) := by
  apply ext
  intro x
  change fderiv ℝ (fun y => Real.cos (f.val y)) x u =
    -(fderiv ℝ f.val x u * Real.sin (f.val x))
  rw [fderiv_cos (diff f x), smul_apply, smul_eq_mul, neg_mul, mul_comm]

theorem D_sin (u : E) (f : Smooth E) : D u (sin f) = D u f * cos f := by
  apply ext
  intro x
  change fderiv ℝ (fun y => Real.sin (f.val y)) x u =
    fderiv ℝ f.val x u * Real.cos (f.val x)
  rw [fderiv_sin (diff f x), smul_apply, smul_eq_mul, mul_comm]

end Smooth

/-- A family of constant directions with dual coordinate maps. The ambient
space may contain other variables, in particular time. -/
structure Axes (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Type*) [DecidableEq I] where
  vec : I → E
  coord : I → E →L[ℝ] ℝ
  dual : ∀ i j, coord j (vec i) = if i = j then 1 else 0

namespace Axes

open Smooth

variable {I : Type*} [DecidableEq I] (a : Axes E I)

def d (i : I) : Smooth E →ₗ[ℝ] Smooth E := D (a.vec i)

theorem d_mul (i : I) (f g : Smooth E) : a.d i (f * g) = a.d i f * g + f * a.d i g :=
  D_mul _ _ _

theorem d_comm (i j : I) (f : Smooth E) : a.d i (a.d j f) = a.d j (a.d i f) :=
  D_comm _ _ _

theorem d_const (i : I) (r : ℝ) : a.d i (const r) = 0 := D_const _ _

variable [Fintype I]

def angle (N : ℝ) (ξ : I → ℝ) : E →L[ℝ] ℝ := ∑ j, (N * ξ j) • a.coord j

def phase (N : ℝ) (ξ : I → ℝ) : Smooth E := ⟨a.angle N ξ, (a.angle N ξ).contDiff (n := ∞)⟩

theorem d_phase (N : ℝ) (ξ : I → ℝ) (i : I) :
    a.d i (a.phase N ξ) = const N * const (ξ i) := by
  apply Smooth.ext
  intro x
  rw [map_mul, ev_const, ev_const]
  change fderiv ℝ (a.angle N ξ) x (a.vec i) = _
  rw [ContinuousLinearMap.fderiv]
  simp [angle, sum_apply, a.dual]

theorem d_cos (N : ℝ) (ξ : I → ℝ) (i : I) :
    a.d i (cos (a.phase N ξ)) = -(const N * const (ξ i) * sin (a.phase N ξ)) := by
  rw [← a.d_phase]
  exact D_cos _ _

theorem d_sin (N : ℝ) (ξ : I → ℝ) (i : I) :
    a.d i (sin (a.phase N ξ)) = const N * const (ξ i) * cos (a.phase N ξ) := by
  rw [← a.d_phase]
  exact D_sin _ _

end Axes

end
end NavierStokes.Stress
