module

public import NavierStokes.Observability.PressureDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Pointwise source estimates for the smooth adjoint equation

Every drift and pressure-Laplacian contribution is bounded by the
inhomogeneous first-order velocity energy. The constants are independent
of the Carleman time and space parameters.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {B u T : Components d} {p : Point d → ℝ} {M : ℝ}

def velocityJet (u : Components d) (x : Point d) :=
  ∑ i, (‖gradient (u i) x‖^2 + u i x ^ 2)

theorem velocityJet_nonneg (u : Components d) (x : Point d) : 0 ≤ velocityJet u x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem jet_value_le (u : Components d) (i : Fin d) (x : Point d) :
    u i x ^ 2 ≤ velocityJet u x :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans
    (Finset.single_le_sum (f := fun i => ‖gradient (u i) x‖^2 + u i x ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i))

theorem jet_dir_le (u : Components d) (i j : Fin d) (x : Point d) :
    dir j (u i) x ^ 2 ≤ velocityJet u x := by
  have h : dir j (u i) x ^ 2 ≤ ‖gradient (u i) x‖^2 := by
    rw [← grad_sum_sq]
    exact Finset.single_le_sum (f := fun j => dir j (u i) x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact h.trans ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (Finset.single_le_sum (f := fun i => ‖gradient (u i) x‖^2 + u i x ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)))

theorem sum_sq_le (f : Fin d → ℝ) :
    (∑ i, f i)^2 ≤ (d:ℝ) * ∑ i, (f i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1:ℝ)) f

theorem sum_sq_uniform {f : Fin d → ℝ} {C : ℝ} (h : ∀ i, (f i)^2 ≤ C) :
    (∑ i, f i)^2 ≤ (d:ℝ)^2 * C := by
  refine (sum_sq_le f).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i)
    (Nat.cast_nonneg _)).trans_eq ?_)
  simp [sq,mul_assoc]

private theorem product_sq {a b X : ℝ} (ha : |a| ≤ M) (hb : b^2 ≤ X) :
    (a*b)^2 ≤ M^2 * X := by
  rw [mul_pow,← sq_abs a]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2) hb (sq_nonneg _) (sq_nonneg _)

theorem drift_sq (hB : ∀ i, CoeffJet D 3 M (B i)) (u : Components d)
    {x : Point d} (hx : x ∈ D.carrier) (i : Fin d) :
    drift B u i x ^ 2 ≤ (d:ℝ)^2 * (4*M^2 * velocityJet u x) := by
  unfold drift
  apply sum_sq_uniform
  intro j
  have hb : |B j x| ≤ M := (hB j).le [] (by simp) x hx
  have hc : |dir i (B j) x| ≤ M := (hB j).le [i] (by simp) x hx
  have h₁ := product_sq hb (jet_dir_le u i j x)
  have h₂ := product_sq hc (jet_value_le u j x)
  linarith only [h₁,h₂,sq_nonneg (B j x * dir j (u i) x + dir i (B j) x * u j x)]

theorem coupling_sq (hB : ∀ i, CoeffJet D 3 M (B i)) (u : Components d)
    {x : Point d} (hx : x ∈ D.carrier) (i j : Fin d) :
    coupling B u i j x ^ 2 ≤ 9*M^2 * velocityJet u x := by
  have hb : |dir i (B j) x| ≤ M := (hB j).le [i] (by simp) x hx
  have hc : |dir i (dir i (B j)) x| ≤ M := (hB j).le [i,i] (by simp) x hx
  let a := dir i (B j) x * dir j (u i) x
  let b := dir i (B j) x * dir i (u j) x
  let c := dir i (dir i (B j)) x * u j x
  have he : 0 ≤ (a+b)^2 + (a+c)^2 + (b-c)^2 := by positivity
  unfold a b c at he
  unfold coupling
  linarith only [he,product_sq hb (jet_dir_le u i j x),
    product_sq hb (jet_dir_le u j i x),product_sq hc (jet_value_le u j x)]

theorem pressure_source_sq (hB : ∀ i, CoeffJet D 3 M (B i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hT : ∀ i, ContDiff ℝ ∞ (T i))
    (hp : ContDiff ℝ ∞ p) (h : PhysicalMomentum D B u T p)
    (hd : SolenoidalOn D u) (ht : SolenoidalOn D T)
    {x : Point d} (hx : x ∈ D.carrier) :
    lap (shiftPressure B u p) x ^ 2 ≤ 9 * (d:ℝ)^4 * M^2 * velocityJet u x := by
  rw [shifted_lap (fun i => (hB i).smooth) hu hT hp h hd ht hx]
  exact (sum_sq_uniform (f := fun i => ∑ j, coupling B u i j x) fun i =>
    sum_sq_uniform (f := fun j => coupling B u i j x) (coupling_sq hB u hx i)).trans_eq (by ring)

theorem heat_source_sq (hB : ∀ i, CoeffJet D 3 M (B i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hp : ContDiff ℝ ∞ p)
    (h : PhysicalMomentum D B u T p) {x : Point d} (hx : x ∈ D.carrier) :
    (∑ i, (T i x - lap (u i) x)^2) ≤ 8 * (d:ℝ)^3 * M^2 * velocityJet u x +
      2 * ‖gradient (shiftPressure B u p) x‖^2 := by
  have hs := shifted_balance (fun i => (hB i).smooth) hu hp h
  have hi (i) : (T i x - lap (u i) x)^2 ≤ 2*((d:ℝ)^2 * (4*M^2 * velocityJet u x)) +
      2*(dir i (shiftPressure B u p) x)^2 := by
    have he : T i x - lap (u i) x = drift B u i x - dir i (shiftPressure B u p) x := by
      linarith only [hs x hx i]
    rw [he]
    linarith only [drift_sq hB u hx i,
      sq_nonneg (drift B u i x + dir i (shiftPressure B u p) x)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,grad_sum_sq,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end NavierStokes.Observability.Heat
