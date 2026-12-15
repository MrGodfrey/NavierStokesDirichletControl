module

public import NavierStokes.BoundaryDirection.LinearBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common exponential cost and polynomial degree for the linear step

The synthesis cost contains a fixed power of the enlarged-domain cost. All constants are chosen independently of the time slab.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

theorem widen_step {B : Background d} {K : Set (Point d)} {h σ S : ℝ} {x : D.VGraph}
    {u : ℝ → D.gradientGraph (Point d)} {e : D.Path} {G : SpaceTime d → Point d}
    {N : ℕ → ℕ} (H : Step D B K a h σ x u e G R N) (hσ : 0 < σ) (hle : R ≤ S) :
    Step D B K a h σ x u e G S N :=
  ⟨H.initial,H.state.mono (mul_le_mul_of_nonneg_right hle (by positivity)),
    H.div,H.pressure,H.smooth,H.compact,H.support,H.wall,H.trace,H.flux,
    fun l t y hy => (H.derivatives l t y hy).trans (mul_le_mul_of_nonneg_right hle (by positivity)),
    fun t ht => ⟨(H.terminal t ht).1,(H.terminal t ht).2.trans
      (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))⟩⟩

def Family.widen {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
    [Fintype (Index D z)] {S : Patch T z Γ} {W : Window a b}
    {G : SpaceTime d → Point d} {k : ℕ} {B M ε : ℝ}
    (H : Family S W G k B ε) (h : B ≤ M) : Family S W G k M ε where
  driver := H.driver
  error := H.error
  smooth := H.smooth
  off := H.off
  bound i := ⟨fun _ => ((H.bound i).1 _).mono h,fun _ hx => ((H.bound i).2 _ hx).mono h⟩
  small := H.small
  wall := H.wall

theorem common_cost (C A L : ℝ) (l : ℕ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      A * Real.exp (C*(h^4)⁻¹) ≤ Real.exp (P*(h^4)⁻¹) ∧
      L * Real.exp (C*(h^4)⁻¹)^l ≤ Real.exp (P*(h^4)⁻¹) := by
  obtain ⟨Q,hQ,hq⟩ := absorb_cost C A
  obtain ⟨Z,_,hz⟩ := absorb_cost (l*C) L
  refine ⟨max Q Z,hQ.trans (le_max_left _ _),?_⟩
  intro h hh
  have h₁ := hq h hh 1 zero_le_one
  have h₂ := hz h hh 1 zero_le_one
  simp only [mul_one] at h₁ h₂
  refine ⟨h₁.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))),?_⟩
  rw [← Real.exp_nat_mul,← mul_assoc]
  exact h₂.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end NavierStokes.BoundaryDirection
