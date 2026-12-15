module

public import NavierStokes.Stress.SmoothKernel
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import NavierStokes.Spaces.Domain
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring

/-!
# Planar derivative recurrence for Step 2 of lem:scalarcone

The derivatives are actual ambient Fréchet derivatives evaluated on the
two unit coordinate vectors. Smoothness and harmonicity are local to an
open patch U. No continuation outside U is assumed.
-/

@[expose] public section
namespace NavierStokes.Stress.HarmonicJet
noncomputable section

open Set Topology
open scoped ContDiff

abbrev Plane := Point 2
abbrev Scalar := Plane → ℝ
abbrev Row := {p : Fin 5 × Fin 5 // p.1.val + p.2.val ≤ 4}
abbrev Col := Option (Fin 5 × Bool)

theorem row_count : Fintype.card Row = 15 := by decide
theorem col_count : Fintype.card Col = 11 := by simp [Col]

/-- false denotes the first coordinate and true the second. -/
def D (b : Bool) (f : Scalar) : Scalar :=
  fun x => fderiv ℝ f x (axis (if b then 1 else 0))

def HarmonicOnPatch (d : Scalar) (U : Set Plane) : Prop :=
  ContDiffOn ℝ ∞ d U ∧ ∀ x ∈ U, D false (D false d) x + D true (D true d) x = 0

variable {U : Set Plane} {f g d : Scalar}

theorem D_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (b : Bool) :
    ContDiffOn ℝ ∞ (D b f) U :=
  (hf.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem D_congr (ho : IsOpen U) (h : EqOn f g U) (b : Bool) :
    EqOn (D b f) (D b g) U := by
  intro x hx
  unfold D
  rw [(h.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq]

theorem D_add (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (b : Bool) : EqOn (D b (f + g)) (D b f + D b g) U := by
  intro x hx
  unfold D
  rw [fderiv_add ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))]
  rfl

theorem D_mul (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (b : Bool) : EqOn (D b (f * g)) (D b f * g + f * D b g) U := by
  intro x hx
  unfold D
  rw [fderiv_mul ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply]
  ring

theorem D_neg (b : Bool) (f : Scalar) : D b (-f) = -D b f := by
  funext x
  simp [D, fderiv_neg]

theorem D_comm (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i j : Bool) :
    EqOn (D i (D j f)) (D j (D i f)) U := by
  intro x hx
  have h := hf.contDiffAt (ho.mem_nhds hx)
  have hh := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply hh (differentiableAt_const _),
    fderiv_clm_apply hh (differentiableAt_const _)]
  simp
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

/-- Two jet coordinates at each positive order k+1. -/
def Q (d : Scalar) (b : Bool) : ℕ → Scalar
  | 0 => D b d
  | k + 1 => D false (Q d b k)

theorem Q_smooth (ho : IsOpen U) (hd : ContDiffOn ℝ ∞ d U) (b : Bool) (k : ℕ) :
    ContDiffOn ℝ ∞ (Q d b k) U := by
  induction k with
  | zero => exact D_smooth ho hd b
  | succ k ih => exact D_smooth ho ih false

theorem Q_y (ho : IsOpen U) (hd : HarmonicOnPatch d U) (k : ℕ) :
    EqOn (D true (Q d false k)) (Q d true (k+1)) U ∧
    EqOn (D true (Q d true k)) (-Q d false (k+1)) U := by
  induction k with
  | zero =>
    refine ⟨D_comm ho hd.1 true false, ?_⟩
    intro x hx
    exact eq_neg_of_add_eq_zero_right (hd.2 x hx)
  | succ k ih =>
    constructor
    · exact (D_comm ho (Q_smooth ho hd.1 false k) true false).trans
        (D_congr ho ih.1 false)
    · have h := (D_comm ho (Q_smooth ho hd.1 true k) true false).trans
        (D_congr ho ih.2 false)
      rw [D_neg] at h
      exact h

/-- The two terms of a weighted order-(k+1) derivative of d. -/
def weighted (a b d : Scalar) (k : ℕ) : Scalar := a * Q d false k + b * Q d true k

theorem weighted_smooth (ho : IsOpen U) {a b : Scalar} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hd : ContDiffOn ℝ ∞ d U) (k : ℕ) :
    ContDiffOn ℝ ∞ (weighted a b d k) U :=
  (ha.mul (Q_smooth ho hd false k)).add (hb.mul (Q_smooth ho hd true k))

/-- Product rule and harmonic reduction as a single recurrence. -/
theorem weighted_step (ho : IsOpen U) {a b : Scalar} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hd : HarmonicOnPatch d U) (k : ℕ) (i : Bool) :
    EqOn (D i (weighted a b d k))
      (weighted (D i a) (D i b) d k +
        weighted (if i then -b else a) (if i then a else b) d (k+1)) U := by
  have h₀ := Q_smooth ho hd.1 false k
  have h₁ := Q_smooth ho hd.1 true k
  intro x hx
  unfold weighted
  rw [D_add (f := a * Q d false k) (g := b * Q d true k) ho (ha.mul h₀) (hb.mul h₁) i hx]
  simp only [Pi.add_apply, Pi.mul_apply, D_mul ho ha h₀ i hx, D_mul ho hb h₁ i hx]
  cases i with
  | false => simp only [Q, Bool.false_eq_true, ↓reduceIte]; ring
  | true =>
    rw [(Q_y ho hd k).1 hx, (Q_y ho hd k).2 hx]
    simp only [↓reduceIte, Pi.neg_apply]
    ring

end
end NavierStokes.Stress.HarmonicJet
