module

public import NavierStokes.Layers.FourierSolution
public import NavierStokes.Layers.FourierSlip
import Mathlib.Tactic.Ring

/-! # The slow-flow cell source lies in the solvable class -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace NavierStokes.Layers

variable {ι : Type} [Fintype ι] {n : ι → ℕ}

theorem Trig.sum {f : ι → ℝ → ℝ} (h : ∀ i, Trig (f i)) :
    Trig (fun θ => ∑ i, f i θ) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using Trig.const 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Cell.sum {f : ι → ℝ → ℝ → ℝ} (h : ∀ i, Cell (f i)) :
    Cell (fun z θ => ∑ i, f i z θ) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using Cell.zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Trig.of_signal (n : ι → ℕ) (u : ι → ℂ) (a : ι → ℝ) :
    Trig (signal n u a) := Trig.sum fun i => (Trig.basic (n i) (u i)).scale (a i)

theorem Cell.of_signal {u : ι → ℝ → ℂ} (n : ι → ℕ) (hu : ∀ i, Damped (u i)) (a : ι → ℝ) :
    Cell (fun z => signal n (fun i => u i z) a) :=
  Cell.sum fun i => (Cell.basic (n i) (hu i)).scale (a i)

theorem Cell.slope (hn : ∀ i, 0 < n i) (a : ι → ℝ) :
    Cell (fun z => signal n (fun i => wallSlope (n i) z) a) :=
  Cell.of_signal (u := fun i => wallSlope (n i)) n
    (fun i => Damped.scale _ (.damped (root_pos (hn i)))) a

theorem wallFactor_signal (n : ι → ℕ) (a : ι → ℝ) (z θ : ℝ) :
    signal n (fun i => wallFactor (n i) z) a θ =
      signal n (fun _ => 1) a θ - signal n (fun i => damp (root (n i)) z) a θ := by
  simp only [signal,wallFactor,wave,sub_mul,Complex.sub_re,mul_sub,Finset.sum_sub_distrib]

theorem wallPrimitive_signal (n : ι → ℕ) (a : ι → ℝ) (z θ : ℝ) :
    signal n (fun i => wallPrimitive (n i) z) a θ =
      z * signal n (fun _ => 1) a θ - signal n (fun i => (root (n i))⁻¹) a θ +
        signal n (fun i => (root (n i))⁻¹ * damp (root (n i)) z) a θ := by
  simp only [signal,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm z,wave_scale _ _ z,mul_one,← mul_sub,← mul_add]
  simp only [wave,wallPrimitive,wallFactor,div_eq_inv_mul,mul_sub,sub_mul,Complex.sub_re,
    mul_one,sub_sub_eq_add_sub,Complex.add_re,add_mul]
  ring

theorem Cell.advection (hn : ∀ i, 0 < n i) (a b : ι → ℝ) :
    Cell (advPair n a b) := by
  have w (u : ι → ℝ) := Cell.of_signal (u := fun i => damp (root (n i))) n
    (fun i => .damped (root_pos (hn i))) u
  have v (u : ι → ℝ) := Trig.of_signal n (fun _ => 1) u
  convert (((w a).mul (w b)).sub ((w a).times_trig (v b))).sub
    ((w b).times_trig (v a)) using 1
  funext z θ
  rw [advPair,wallFactor_signal,wallFactor_signal]
  ring

theorem Cell.normal (hn : ∀ i, 0 < n i) (a b : ι → ℝ) :
    Cell (normalPair n a b) := by
  have w := Cell.of_signal (u := fun i z => (root (n i))⁻¹ * damp (root (n i)) z) n
    (fun i => .scale _ (.damped (root_pos (hn i)))) a
  have v := Trig.of_signal n (fun _ => 1) a
  have u := Trig.of_signal n (fun i => (root (n i))⁻¹) a
  have c := slope hn b
  convert ((((c.times_trig v).times_z).sub (c.times_trig u)).add (w.mul c)).scale (-1) using 1
  funext z θ
  rw [normalPair,wallPrimitive_signal]
  ring

end NavierStokes.Layers

namespace NavierStokes.Domain

open Layers

variable {d : ℕ} {D : Domain d} {B ω₀ : Set (Point d)} {ε κ : ℝ} {I : Set ℝ}

theorem SlipFamily.cellSource_mem (A : D.SlipFamily B I κ) (t : ℝ) (x : Point d)
    (i : Fin d) (K : Fin A.count → ℝ) : Cell (A.cellSource t x i K) := by
  have h (j : Fin d) : Cell (A.cellAdv t x j) :=
    Cell.sum fun k => Cell.advection A.positive (A.modeValue t x k) (A.modeDiff t x k j)
  exact ((Cell.slope A.positive K).add ((h i).sub ((Cell.sum fun j =>
    (h j).scale (D.normalExtension x j)).scale (D.normalExtension x i)))).add
      (Cell.sum fun j => Cell.normal A.positive (A.modeDiff t x j j) (A.modeValue t x i))

theorem SlowFlow.cell_solution (S : D.SlowFlow B ω₀ ε κ) {t : ℝ} (ht : t ∈ Icc 0 ε)
    {x : Point d} (hx : x ∈ frontier D.carrier) (i : Fin d) (K : Fin S.A.count → ℝ)
    {b : ℝ → ℝ} (hb : Trig b) (hm : avg b = 0) :
    ∃ V, Cell V ∧ (∀ z θ, heat V z θ = -S.A.cellSource t x i K z θ) ∧
      V 0 = fun θ => -S.U t x i - b θ :=
  ((S.A.cellSource_mem t x i K).solvable_iff ((Trig.const _).sub hb)).2
    (S.cell_compatibility ht hx i K hb.smooth.continuous hm)

end NavierStokes.Domain
