module

public import NavierStokes.Stress.RotationBalance
public import NavierStokes.Layers.ComplexBasis
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Layers
open scoped ComplexConjugate

variable {p : Point 3} {n m : ℕ}

def spinUnit : Bool → ℂ
  | false => 1
  | true => Complex.I

def spinPhase (n m : ℕ) (i j : Bool) (θ : ℝ) :=
  wave n (spinUnit i) θ * wave m (-spinUnit j / root m) θ

theorem spinPhase_trig (n m : ℕ) (i j : Bool) : Trig (spinPhase n m i j) :=
  (Trig.basic _ _).mul (Trig.basic _ _)

theorem root_eq (n : ℕ) : root n = Torque.mu n := by
  have he : Real.sqrt ((n : ℝ) / 2) = Torque.denom n / 2 := by
    apply (sq_eq_sq₀ (by positivity) (by unfold Torque.denom; positivity)).mp
    rw [div_pow,Torque.denom,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  apply Complex.ext <;> simp [root,Torque.mu,he]

theorem spinPhase_off (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) (i j : Bool) :
    avg (spinPhase n m i j) = 0 := by
  unfold spinPhase
  rw [avg_wave_mul (by exact_mod_cast hn) (by exact_mod_cast hm),ite_eq_right
    (by exact_mod_cast hne : (n : ℤ) ≠ m)]

theorem spinPhase_fst (hn : 0 < n) :
    avg (spinPhase n n false true) = -(1/2) * (Torque.denom n)⁻¹ := by
  unfold spinPhase
  rw [avg_wave_mul (by exact_mod_cast hn) (by exact_mod_cast hn),ite_eq_left rfl,
    root_eq,div_eq_mul_inv _ (Torque.mu n),Torque.mu_inv hn]
  simp [spinUnit,Complex.div_ofReal_re,Complex.div_ofReal_im]

theorem spinPhase_snd (hn : 0 < n) :
    avg (spinPhase n n true false) = (1/2) * (Torque.denom n)⁻¹ := by
  unfold spinPhase
  rw [avg_wave_mul (by exact_mod_cast hn) (by exact_mod_cast hn),ite_eq_left rfl,
    root_eq,div_eq_mul_inv _ (Torque.mu n),Torque.mu_inv hn]
  simp [spinUnit,Complex.div_ofReal_re,Complex.div_ofReal_im]

def φmode (M : Mode D Q) : Bool → Point 3 → ℝ
  | false => M.realPotential
  | true => M.imagPotential

def input (M : Mode D Q) : Bool → 𝓓(D.region, ℝ)
  | false => M.realInput
  | true => M.imagInput

theorem rep (M : Mode D Q) (i : Bool) : WaveRep D (input M i) (φmode M i) := by
  cases i
  · exact M.realRep
  exact M.imagRep

theorem inside (M : Mode D Q) (i : Bool) : tsupport (input M i) ⊆ Q := by
  cases i
  · exact M.realSupport
  exact M.imagSupport

theorem spinPhase_sum (M : Mode D Q) (T : D.TubeWidth) (hn : 0 < n)
    (hp : p ∈ tangentMotions D field) :
    (∑ i : Bool, ∑ j : Bool, avg (spinPhase n n i j) *
      pairing D p (φmode M i) (φmode M j)) =
      (Area.surfaceScale 3 : ℝ) * M.moment T n p := by
  have hd (i) : pairing D p (φmode M i) (φmode M i) = 0 :=
    mixed_zero hp (rep M i).regular (rep M i).wall
  have hs : pairing D p (φmode M false) (φmode M true) =
      -pairing D p (φmode M true) (φmode M false) :=
    mixed_skew hp M.realRep.regular M.imagRep.regular M.realRep.wall M.imagRep.wall
  simp only [Fintype.sum_bool,hd,hs,spinPhase_fst hn,spinPhase_snd hn]
  rw [Mode.moment_apply,Mode.force,firstForce_moment T n M.realRep M.imagRep hp]
  simp only [φmode]
  ring

end
end NavierStokes.Stress.Rotation
