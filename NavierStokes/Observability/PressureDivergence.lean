module

public import NavierStokes.Observability.PressurePhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divergence identities in the open fluid domain

Only identities on the open physical domain are differentiated.
There is no assumption on the divergence of any ambient extension.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {B u T : Components d} {p : Point d → ℝ}

/-- Spatial incompressibility on the open domain. -/
def SolenoidalOn (D : Domain d) (u : Components d) :=
  ∀ x ∈ D.carrier, ∑ i, dir i (u i) x = 0

theorem dir_eq_on {f g : Point d → ℝ} (h : EqOn f g D.carrier) {x : Point d}
    (hx : x ∈ D.carrier) (i : Fin d) :
    dir i f x = dir i g x := by
  have he : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (D.isOpen.mem_nhds hx) fun _ hy => h hy
  rw [dir,dir,he.fderiv_eq]

theorem SolenoidalOn.direction (h : SolenoidalOn D u) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (j : Fin d) : SolenoidalOn D (fun i => dir j (u i)) := by
  intro x hx
  have he : EqOn (fun y => ∑ i, dir i (u i) y) (fun _ => 0) D.carrier :=
    fun _ hy => h _ hy
  have hd := dir_eq_on he hx j
  rw [dir_sum_fn (fun i => dir_smooth (hu i) i)] at hd
  refine (Finset.sum_congr rfl (fun i _ => dir_comm (hu i) i j x)).trans ?_
  exact hd.trans (by simp [dir])

theorem SolenoidalOn.lap (h : SolenoidalOn D u) (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    SolenoidalOn D (fun i => Heat.lap (u i)) := by
  intro x hx
  have he (i) : dir i (Heat.lap (u i)) x = ∑ j, dir i (dir j (dir j (u i))) x := by
    rw [funext (lap_sum (hu i)),dir_sum_fn (fun j => dir_smooth (dir_smooth (hu i) j) j)]
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun j _ =>
    ((h.direction hu j).direction (fun i => dir_smooth (hu i) j) j) x hx)

theorem solenoidal_time {I : Set ℝ} {U : ℝ → Components d}
    (hu : ∀ i, Regular I (fun t => U t i)) (hi : IsOpen I)
    (h : ∀ t ∈ I, SolenoidalOn D (U t)) {t : ℝ} (ht : t ∈ I) :
    SolenoidalOn D (componentTime U t) := by
  intro x hx
  have he : (fun s => ∑ i, dir i (U s i) x) =ᶠ[𝓝 t] fun _ => 0 :=
    Filter.mem_of_superset (hi.mem_nhds ht) fun s hs => h s hs x hx
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hu i).diff_time ht i x)
  exact hd.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq he)

theorem dir_add {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) (x : Point d) :
    dir i (fun y => f y + g y) x = dir i f x + dir i g x := by
  unfold dir
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem pressure_div (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hT : ∀ i, ContDiff ℝ ∞ (T i))
    (hp : ContDiff ℝ ∞ p) (h : PressureBalance D B u T p)
    (hd : SolenoidalOn D u) (ht : SolenoidalOn D T) {x : Point d} (hx : x ∈ D.carrier) :
    lap p x = ∑ i, dir i (drift B u i) x := by
  have he (i : Fin d) : dir i (drift B u i) x =
      dir i (T i) x + (dir i (dir i p) x - dir i (lap (u i)) x) := by
    have he' : EqOn (drift B u i)
        (fun y => T i y + (dir i p y - lap (u i) y)) D.carrier :=
      fun y hy => (h y hy i).symm
    rw [dir_eq_on he' hx i,dir_add (hT i) ((dir_smooth hp i).sub (lap_smooth (hu i))),
      dir_sub (dir_smooth hp i) (lap_smooth (hu i))]
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,ht x hx,
    (hd.lap hu) x hx,zero_add,sub_zero]
  exact lap_sum hp x

/-- The remaining pointwise contribution involves derivatives of B
through order two and derivatives of u through order one. -/
def coupling (B u : Components d) (i j : Fin d) (x : Point d) :=
  dir i (B j) x * (dir j (u i) x - dir i (u j) x) - dir i (dir i (B j)) x * u j x

theorem drift_div (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hd : SolenoidalOn D u)
    {x : Point d} (hx : x ∈ D.carrier) :
    (∑ i, dir i (drift B u i) x) = ∑ i, ∑ j, coupling B u i j x := by
  have he (i : Fin d) : dir i (drift B u i) x =
      ∑ j, (coupling B u i j x + B j x * dir i (dir j (u i)) x) := by
    let g := fun j y => B j y * dir j (u i) y
    let h := fun j y => dir i (B j) y * u j y
    have hg (j) : ContDiff ℝ ∞ (g j) := (hB j).mul (dir_smooth (hu i) j)
    have hh (j) : ContDiff ℝ ∞ (h j) := (dir_smooth (hB j) i).mul (hu j)
    unfold drift
    erw [dir_sum_fn (fun j => (hg j).sub (hh j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [dir_sub (hg j) (hh j)]
    unfold g h
    rw [dir_mul (hB j) (dir_smooth (hu i) j),dir_mul (dir_smooth (hB j) i) (hu j)]
    unfold coupling
    ring
  simp only [he,Finset.sum_add_distrib]
  suffices (∑ i, ∑ j, B j x * dir i (dir j (u i)) x) = 0 by rw [this,add_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [← Finset.mul_sum,(hd.direction hu j) x hx,mul_zero]

theorem shifted_lap (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hT : ∀ i, ContDiff ℝ ∞ (T i))
    (hp : ContDiff ℝ ∞ p) (h : PhysicalMomentum D B u T p)
    (hd : SolenoidalOn D u) (ht : SolenoidalOn D T)
    {x : Point d} (hx : x ∈ D.carrier) :
    lap (shiftPressure B u p) x = ∑ i, ∑ j, coupling B u i j x :=
  (pressure_div hu hT (shift_smooth hB hu hp) (shifted_balance hB hu hp h) hd ht hx).trans
    (drift_div hB hu hd hx)

end NavierStokes.Observability.Heat
