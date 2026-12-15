module

public import NavierStokes.Layers.FourierPair
public import NavierStokes.Potential.MotionSlow
import Mathlib.Tactic.Linarith

/-! # Identification of the averaged first moment with minus the prescribed slip -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace NavierStokes.Domain.SlipFamily

open Layers

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {I : Set ℝ} {κ : ℝ}
  (A : D.SlipFamily B I κ)

theorem freq_injective : Function.Injective A.n := by
  apply StrictMono.injective
  intro i j hij
  have h := A.separated i j hij
  have := A.positive i
  omega

def modeValue (t : ℝ) (x : Point d) (i : Fin d) (l : Fin A.count) :=
  (A.mode l).U t x i

def modeDiff (t : ℝ) (x : Point d) (j i : Fin d) (l : Fin A.count) :=
  D.wallDiff j ((A.mode l).components i t) x

def cellAdv (t : ℝ) (x : Point d) (i : Fin d) (z θ : ℝ) :=
  ∑ j, advPair A.n (A.modeValue t x j) (A.modeDiff t x j i) z θ

def cellNormal (t : ℝ) (x : Point d) (i : Fin d) (z θ : ℝ) :=
  ∑ j, normalPair A.n (A.modeDiff t x j j) (A.modeValue t x i) z θ

def cellSource (t : ℝ) (x : Point d) (i : Fin d) (K : Fin A.count → ℝ) (z θ : ℝ) :=
  Layers.signal A.n (fun l => wallSlope (A.n l) z) K θ +
    (A.cellAdv t x i z θ - D.normalExtension x i *
      ∑ j, D.normalExtension x j * A.cellAdv t x j z θ) + A.cellNormal t x i z θ

theorem cellAdv_moment (t : ℝ) (x : Point d) (i : Fin d) :
    Moment (A.cellAdv t x i) (∑ l, (1/(4*(A.n l:ℝ))) *
      D.wallAdvection (A.mode l).components i t x) := by
  apply (Moment.sum (fun j => Moment.advection A.positive A.freq_injective
    (A.modeValue t x j) (A.modeDiff t x j i))).eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [modeValue,modeDiff,wallAdvection,tangential,Finset.sum_apply,Pi.mul_apply,
    WallMode.components,← Finset.sum_mul]
  rw [mul_comm]

theorem cellNormal_moment (t : ℝ) (x : Point d) (i : Fin d) :
    Moment (A.cellNormal t x i) (∑ l, (1/(2*(A.n l:ℝ))) *
      D.wallExpansion (A.mode l).components i t x) := by
  apply (Moment.sum (fun j => Moment.normal A.positive A.freq_injective
    (A.modeDiff t x j j) (A.modeValue t x i))).eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [modeValue,modeDiff,wallExpansion,tangential,Finset.sum_apply,Pi.mul_apply,
    WallMode.components,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cellAdv_projected_moment (t : ℝ) (x : Point d) (i : Fin d) :
    Moment (fun z θ => A.cellAdv t x i z θ - D.normalExtension x i *
      ∑ j, D.normalExtension x j * A.cellAdv t x j z θ)
      (∑ l, (1/(4*(A.n l:ℝ))) * D.projectWall (D.wallAdvection (A.mode l).components) i t x) := by
  apply ((A.cellAdv_moment t x i).sub ((Moment.sum fun j =>
    (A.cellAdv_moment t x j).scale (D.normalExtension x j)).scale (D.normalExtension x i))).eq
  simp only [projectWall,normalFamily,Pi.sub_apply,Pi.mul_apply,Finset.sum_apply,
    mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The amplitudes K include the geometry term and can be arbitrary
since the corresponding linear signal has exactly zero mean. -/
theorem cellSource_moment (t : ℝ) (x : Point d) (i : Fin d) (K : Fin A.count → ℝ) :
    Moment (A.cellSource t x i K) (-A.mean i t x) := by
  apply (((Moment.linear A.positive (fun z l => wallSlope (A.n l) z) K).add
    (A.cellAdv_projected_moment t x i)).add (A.cellNormal_moment t x i)).eq
  rw [zero_add,← Finset.sum_add_distrib]
  simp only [mean,weightedSlip,slip,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

end NavierStokes.Domain.SlipFamily

namespace NavierStokes.Domain.SlowFlow

open Layers

variable {d : ℕ} {D : Domain d} {B ω₀ : Set (Point d)} {ε κ : ℝ}
  (S : D.SlowFlow B ω₀ ε κ)

theorem cell_compatibility {t : ℝ} (ht : t ∈ Icc 0 ε) {x : Point d}
    (hx : x ∈ frontier D.carrier) (i : Fin d) (K : Fin S.A.count → ℝ)
    {b : ℝ → ℝ} (hb : Continuous b) (hm : avg b = 0) :
    (∫ z in Ioi 0, z * avg (S.A.cellSource t x i K z)) =
      avg (fun θ => -S.U t x i - b θ) := by
  rw [(S.A.cellSource_moment t x i K).value,
    avg_sub (continuous_const (y := -S.U t x i)) hb,avg_const,hm,sub_zero,S.wall t ht x hx i]

end NavierStokes.Domain.SlowFlow
