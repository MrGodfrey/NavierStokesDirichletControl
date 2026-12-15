module

public import NavierStokes.BoundaryDirection.WavePhase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds and half-period symmetry of the linear angular fields -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave NormalOuter Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B δ : ℝ} {U : SpaceTime d → Point d} {v : Driver D J K}

def tailCost (f : Layers.Profile) := oscCost (radialTail f 0)

namespace Tone

variable (a : Tone)

def leadCost := oscCost a.signal + tailCost a.first
def geoCost := tailCost (resonant a.first) + tailCost a.tail.first
def correctCost := a.primitiveCost + a.tail.primitiveCost

end Tone

namespace LinearBlock

variable (X : LinearBlock T k B U v) (a : Tone)

theorem lead_bound (hδ : ‖δ‖ ≤ 1) :
    HarmonicBound D J k (a.leadCost*B) (X.leading a δ) (X.potential a δ) := by
  rw [Tone.leadCost,add_mul]
  exact (Driver.harmonic X.speed a).add ((X.main.estimate a.first_mem).smul hδ)

theorem geo_bound :
    HarmonicBound D J k (a.geoCost*B) (X.harmonic a) (X.pressure a) := by
  rw [Tone.geoCost,add_mul]
  exact (X.geometry.estimate a.first_mem.resonant_mem).add (X.boundary.estimate a.tail.first_mem)

theorem correction_bound (hB : 0 ≤ B) (hδ : ‖δ‖ ≤ 1) :
    CorrectionBound D J k (a.correctCost*B) U
      (X.leading a δ) (X.correction a δ) (X.projection a δ) := by
  rw [Tone.correctCost,add_mul,leading,Linked.value,a.tail_signal]
  exact (corrected a X.speed.smooth X.first hB).add
    ((corrected a.tail X.main.outer.smoothU X.second hB).smul hδ)

theorem lead_odd (δ : ℝ) : Anti (X.leading a δ) :=
  (angular_odd a.anti _).add ((X.main.anti a.first_mem a.first_odd).smul δ)

theorem geo_odd : Anti (X.harmonic a) :=
  (X.geometry.anti a.first_mem.resonant_mem a.first_odd.resonance).add
    (X.boundary.anti a.tail.first_mem a.tail.first_odd)

end LinearBlock

namespace Blocks

variable {ι : Type} [Fintype ι] {M : ℝ} {v : ι → Driver D J K}
  (X : Blocks T k M B U v) (a : ι → Tone)

def leadCost := ∑ i, (a i).leadCost
def geoCost := ∑ i, (a i).geoCost
def correctCost := ∑ i, (a i).correctCost
def secondCost := ∑ i, ∑ j, tailCost ((a i).second (a j))
def thirdCost := ∑ i, ∑ j, ∑ l, tailCost ((a i).third (a j) (a l))

theorem lead_bound (hδ : ‖δ‖ ≤ 1) :
    HarmonicBound D J k (leadCost a*M*B) (X.leading a δ) (X.potential a δ) := by
  rw [mul_assoc]
  exact HarmonicBound.sum (fun i => (X.line i).lead_bound (a i) hδ)

theorem geo_bound :
    HarmonicBound D J k (geoCost a*M*B) (X.harmonic a) (X.pressure a) := by
  rw [mul_assoc]
  exact HarmonicBound.sum (fun i => (X.line i).geo_bound (a i))

theorem correction_bound (hδ : ‖δ‖ ≤ 1) :
    CorrectionBound D J k (correctCost a*M*B) U
      (X.leading a δ) (X.correction a δ) (X.projection a δ) := by
  rw [mul_assoc]
  have hb := mul_nonneg (zero_le_one.trans X.positive) X.nonneg
  exact CorrectionBound.sum (fun i => (X.line i).correction_bound (a i) hb hδ)

theorem higher_bound (hB : B ≤ 1) (hδ : ‖Real.sqrt δ‖ ≤ 1) :
    HarmonicBound D J k ((secondCost a+thirdCost a)*M*B^2)
      (X.higher a δ) (X.higherPotential a δ) := by
  have h₁ := HarmonicBound.sum (fun i => HarmonicBound.sum fun j =>
    (X.quadratic i j).estimate ((a i).second_mem (a j)))
  have h₂ := HarmonicBound.sum (fun i => HarmonicBound.sum fun j => HarmonicBound.sum fun l =>
    (X.cubic i j l).estimate ((a i).third_mem (a j) (a l)))
  have hC : 0 ≤ thirdCost a := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun l _ => oscCost_nonneg _
  have hM := zero_le_one.trans X.positive
  rw [mul_assoc,add_mul]
  exact h₁.add ((h₂.smul hδ).mono (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one X.nonneg hB (by decide : 2 ≤ 3)) hM) hC))

end Blocks
end NavierStokes.BoundaryDirection
