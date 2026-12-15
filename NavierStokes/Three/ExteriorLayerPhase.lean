module

public import NavierStokes.Three.ExteriorLayerRepair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Recombining the two real waves of one complex frequency -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Distributions

namespace NavierStokes.Three

open Domain Stress Stress.External.Rigid Layers

variable {D : Domain 3} {Q : Set (Point 3)} {T : D.TubeWidth}
  {ι J : Type} {B C κ δ : ℝ}

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth)

open Torque

def unit (i : Bool) : ℂ := if i then Complex.I else 1

theorem phase_eq (n : ℕ) (i : Bool) (t δ : ℝ) :
    wave n (unit i) (t / δ^2) = Real.cos ((n:ℝ)/δ^2*t + phaseOffset i) := by
  rw [show (n:ℝ)/δ^2*t = (n:ℝ)*(t/δ^2) by ring]
  generalize t / δ ^ 2 = θ
  cases i <;> simp [unit,wave,phase,phaseOffset,Complex.exp_re,Complex.exp_im,Real.cos_add]

theorem mix_eq {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    wave n (-unit false / root n) θ =
      (-wave n (unit false) θ + wave n (unit true) θ) * (denom n)⁻¹ ∧
    wave n (-unit true / root n) θ =
      (-wave n (unit false) θ - wave n (unit true) θ) * (denom n)⁻¹ := by
  rw [Rotation.root_eq,div_eq_mul_inv _ (mu n),div_eq_mul_inv _ (mu n),mu_inv hn]
  simp [unit,wave,Complex.div_ofReal_re,Complex.div_ofReal_im]
  simp only [div_eq_mul_inv]
  constructor <;> ring

def correction (T : D.TubeWidth) (j : ι × Bool) (θ : ℝ) (x : Point 3) :=
  wave (M.n j.1) (-unit j.2 / root (M.n j.1)) θ •
    T.repair (D.surfaceDiv (M.A j)) x

theorem pair_correction (i : ι) (θ : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    (∑ j : Bool, M.correction T (i,j) θ x) =
    ∑ j : Bool, wave (M.n i) (unit j) θ • M.b T (i,j) x := by
  let d := (denom (M.n i))⁻¹
  let A := fun j => T.repair (D.surfaceDiv (M.A (i,j))) x
  have hr : M.b T (i,false) x = (-d) • A false + (-d) • A true := by
    refine repair_mix T (M.wall_load _) (M.wall_load _) (M.load _) ?_ hx
    intro y hy
    rw [M.wall_div _ hy,M.wall_div _ hy]
    rfl
  have hi : M.b T (i,true) x = (-d) • A true + d • A false := by
    refine repair_mix T (M.wall_load _) (M.wall_load _) (M.load _) ?_ hx
    intro y hy
    rw [M.wall_div _ hy,M.wall_div _ hy]
    rfl
  rw [Fintype.sum_bool,Fintype.sum_bool,hr,hi]
  simp only [correction,(mix_eq (M.pos i) θ).1,(mix_eq (M.pos i) θ).2]
  dsimp only [A,d]
  module

variable [Fintype ι]

theorem correction_sum (α : ι → Smooth ℝ) (δ t : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    (∑ j : ι × Bool, (α j.1).val t •
      (wave (M.n j.1) (unit j.2) (t/δ^2) • M.A j x +
        δ • M.correction T j (t/δ^2) x)) = M.outer T α δ t x := by
  rw [outer,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← Finset.smul_sum,Finset.sum_add_distrib,← Finset.smul_sum,M.pair_correction T i _ hx]
  rw [Finset.smul_sum,← Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [phase_eq]
  module

end Exterior

end NavierStokes.Three
