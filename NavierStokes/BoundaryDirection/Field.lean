module

public import NavierStokes.BoundaryDirection.LinearWall
public import NavierStokes.BoundaryDirection.NormalTrace
import Mathlib.Tactic.Module

/-! # The full fast perturbation and its exact trace -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection.Blocks

open Linear NormalWave Layers NormalOuter

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B M δ : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d}

variable (X : Blocks T k M B U v) (a : ι → Tone)

def leading (δ : ℝ) := ∑ i, (X.line i).leading (a i) δ
def potential (δ : ℝ) := ∑ i, (X.line i).potential (a i) δ
def harmonic := ∑ i, (X.line i).harmonic (a i)
def pressure := ∑ i, (X.line i).pressure (a i)
def correction (δ : ℝ) := ∑ i, (X.line i).correction (a i) δ
def projection (δ : ℝ) := ∑ i, (X.line i).projection (a i) δ

def higher (δ : ℝ) :=
  (∑ i, ∑ j, (X.quadratic i j).value ((a i).second (a j))) +
    Real.sqrt δ • (∑ i, ∑ j, ∑ l, (X.cubic i j l).value ((a i).third (a j) (a l)))

def higherPotential (δ : ℝ) :=
  (∑ i, ∑ j, (X.quadratic i j).potential ((a i).second (a j))) +
    Real.sqrt δ • (∑ i, ∑ j, ∑ l, (X.cubic i j l).potential ((a i).third (a j) (a l)))

def outer (δ : ℝ) :=
  NormalOuter.velocity δ (X.leading a δ) (X.harmonic a) (X.higher a δ) (X.correction a δ)

def linear (δ : ℝ) := ∑ i, (X.line i).layer (a i) δ

def second (δ : ℝ) :=
  ∑ i, ∑ j, (X.quadratic i j).closed T ((a i).second (a j)) δ

def third (δ : ℝ) :=
  ∑ i, ∑ j, ∑ l, (X.cubic i j l).closed T ((a i).third (a j) (a l)) δ

def innerLayer (δ : ℝ) :=
  X.linear a δ + X.second a δ + Real.sqrt δ • X.third a δ

def field (δ : ℝ) := X.outer a δ + X.innerLayer a δ

theorem linear_wall (hδ : 0 < δ) (t : ℝ) (hx : x ∈ frontier D.carrier) :
    X.linear a δ (t,x) + (Real.sqrt δ)⁻¹ • X.leading a δ (t/δ^2) (t,x) +
        (δ*Real.sqrt δ) • X.harmonic a (t/δ^2) (t,x) +
        (δ*Real.sqrt δ) • X.correction a δ (t/δ^2) (t,x) =
      ((Real.sqrt δ)⁻¹ * ∑ i, (a i).signal (t/δ^2) * (v i).F (t,x)) • (-D.normal x) := by
  rw [mul_smul (Real.sqrt δ)⁻¹,Finset.sum_smul]
  simp only [linear,leading,harmonic,correction,Finset.sum_apply,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearBlock.wall _ _ hδ t hx,mul_smul]

theorem higher_wall (δ t : ℝ) (hx : x ∈ frontier D.carrier) :
    X.second a δ (t,x) + Real.sqrt δ • X.third a δ (t,x) + δ • X.higher a δ (t/δ^2) (t,x) =
      -average a (fun i => (v i).layer t x) (fun i => (v i).F (t,x)) := by
  simp only [second,third,higher,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_add,
    average,← Finset.sum_neg_distrib]
  rw [add_add_add_comm,smul_comm δ (Real.sqrt δ),← smul_add]
  have hh : (∑ i, ∑ j, ∑ l, (X.cubic i j l).closed T ((a i).third (a j) (a l)) δ (t,x)) +
      δ • (∑ i, ∑ j, ∑ l, (X.cubic i j l).value ((a i).third (a j) (a l)) (t/δ^2) (t,x)) = 0 := by
    simp only [Finset.smul_sum,← Finset.sum_add_distrib,fun i j l =>
      (X.cubic i j l).wall T ((a i).third_mem (a j) (a l)) δ t hx,
      Tone.third_wall,zero_smul,Finset.sum_const_zero]
  rw [hh,smul_zero,add_zero]
  simp only [Finset.smul_sum,← Finset.sum_add_distrib,fun i j =>
    (X.quadratic i j).wall T ((a i).second_mem (a j)) δ t hx,Tone.second_wall,
    quad,neg_smul,Finset.sum_neg_distrib]

theorem wall (hδ : 0 < δ) (t : ℝ) (hx : x ∈ frontier D.carrier) :
    X.field a δ (t,x) =
      ((Real.sqrt δ)⁻¹ * ∑ i, (a i).signal (t/δ^2) * (v i).F (t,x)) • (-D.normal x) -
      average a (fun i => (v i).layer t x) (fun i => (v i).F (t,x)) := by
  rw [sub_eq_add_neg,← X.linear_wall a hδ t hx,← X.higher_wall a δ t hx]
  simp only [field,outer,NormalOuter.velocity,harmonicPart,NormalOuter.run,innerLayer,
    Pi.add_apply,Pi.smul_apply]
  module

end NavierStokes.BoundaryDirection.Blocks
