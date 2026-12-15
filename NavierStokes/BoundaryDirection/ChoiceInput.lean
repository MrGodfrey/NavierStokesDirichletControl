module

public import NavierStokes.BoundaryDirection.ChoiceCost
public import NavierStokes.BoundaryDirection.LinearStep
public import NavierStokes.BoundaryDirection.WaveGoal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous bounds for the linear trajectory and its prescribed wall value

The inverse power N is determined by finitely many derivative orders
after fixing the integration count. It is at least one, so the singular
strong norm of the slow lift is absorbed into the squared amplitude. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}
open Iteration Real
open Iteration.Mode (normal)

variable {m n j N : ℕ} {r c δ₀ A B C W ε σ : ℝ}
open BoundaryDirection NormalWave

variable {T : D.TubeWidth} {z : Point d} {Γ J : Set (Point d)} [Fintype (Index D z)]
  {P : Patch T z Γ} {κ : ℕ} {x : D.VGraph} {g : SpaceTime d → Point d}
  {u : ℝ → D.gradientGraph (Point d)} {e : D.Path} {l : ℕ → ℕ}

def restrict_family {V : BoundaryDirection.Window a b} (H : Family P V g κ R ε)
    (hj : j ≤ κ) (hR : R ≤ B) : Family P V g j B ε where
  driver := H.driver
  error := H.error
  smooth := H.smooth
  off := H.off
  bound i := ⟨fun _ => (((H.bound i).1 _).lower hj).mono hR,
    fun _ hx => (((H.bound i).2 _ hx).lower hj).mono hR⟩
  small p hp := (H.small p hp).lower hj
  wall := H.wall

theorem step_wall (H : Step D G J a h σ x u e g R l) (hJ : J ⊆ P.inner)
    (t : ℝ) (y : Point d) (hy : y ∈ frontier D.carrier) (hv : g (t,y) ≠ 0) :
    y ∈ P.inner := by
  by_contra ho
  apply hv
  apply PiLp.ext
  intro i
  by_contra h
  exact ho (hJ (H.wall i (subset_closure ⟨hy,h⟩)).2)

theorem wall_jet_bound (hr : r ∈ Ioo 0 1) (hσ : σ ∈ Ioc 0 1) (hW : 0 ≤ W)
    (hj : j ≤ N) :
    W*r*σ⁻¹^j ≤ √r*(W*σ⁻¹^N) := by
  have hr' : r ≤ √r := (Real.le_sqrt hr.1.le hr.1.le).mpr
    (pow_le_of_le_one hr.1.le hr.2.le (by decide))
  have hs := (one_le_inv₀ hσ.1).mpr hσ.2
  rw [← mul_assoc (√r),mul_comm (√r) W]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr' hW)
    (pow_le_pow_right₀ hs hj) (by positivity) (by positivity)

theorem wall_strong_bound (hr : 0 < r) (hσ : σ ∈ Ioc 0 1) (hW : 1 ≤ W)
    (hj : 1 ≤ N) (hA : 1 ≤ A) :
    W*r*σ⁻¹ ≤ (A * (√r*(W*σ⁻¹^N)))^2 := by
  have hs := (one_le_inv₀ hσ.1).mpr hσ.2
  have hn : σ⁻¹ ≤ σ⁻¹^N := le_self_pow₀ hs (by omega)
  have hw := zero_le_one.trans hW
  apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hA) |>.trans_eq
    (mul_pow A (√r*(W*σ⁻¹^N)) 2).symm)
  rw [mul_pow,Real.sq_sqrt hr.le,mul_pow,mul_comm W r,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (le_self_pow₀ hW (by decide))
    (hn.trans (le_self_pow₀ (hs.trans hn) (by decide))) (by positivity) (sq_nonneg _)) hr.le

theorem step_bound (H : Step D G J a h σ x u e g (W*r) l) (hr : r ∈ Ioo 0 1)
    (hσ : σ ∈ Ioc 0 1) (hW : 0 ≤ W) (hn : ∀ i ≤ m, l i ≤ N) :
    OnClosure D m g (√r*(W*σ⁻¹^N)) := by
  rintro ⟨t,y⟩ hy i hi
  exact (H.derivatives i t y hy).trans (wall_jet_bound hr hσ hW (hn i hi))

theorem step_background {L₀ : ℝ} {err : SpaceTime d → Point d}
    (L : LinearStep D G a h σ x g err j S R L₀) (hL : L₀ ≤ 1)
    (hG : NormalOuter.BoundOn D (Icc s t) j G.field M)
    (ha : s ≤ a) (hb : a+h ≤ t) (hh : 0 < h) (hσ : 0 < σ) :
    NormalOuter.BoundOn D (Icc (a+σ/2) (a+29*h/32)) j (G.field+L.U) (M+1) := by
  intro r hr y hy
  have ht : r ∈ Icc s t := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  exact (hG r ht y hy).add ((L.jets r hr y hy).mono hL) G.smooth.contDiffAt L.smooth.contDiffAt

end NavierStokes.Linear.Boundary
