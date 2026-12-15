module

public import NavierStokes.Energy.PhysicalDynamics
public import NavierStokes.Spaces.ConvectionSkew
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates for the free Galerkin approximations
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} (D : Domain d) {a b ν : ℝ} {f : ℝ → D.VDual}
  {n : ℕ} {y : D.Velocity} {u : ℝ → D.trial n}

variable {hd : d = 2 ∨ d = 3}

private theorem test_energy {W G : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {v : ℝ → W} {t : ℝ} {v' : W}
    (K : W → G) (F : W → ℝ) (B : W → ℝ) (hB : B (v t) = 0)
    (hder : HasDerivAt v v' t)
    (htest : ∀ z : W, HasDerivAt (fun s => ⟪z, v s⟫)
      (-ν * ⟪K z, K (v t)⟫ - B z + F z) t) :
    HasDerivAt (fun s => ‖v s‖ ^ 2) (2 * (F (v t) - ν * ‖K (v t)‖ ^ 2)) t := by
  have hz := (hasDerivAt_const t (v t)).inner ℝ hder
  rw [inner_zero_left, add_zero] at hz
  have he := hz.unique (htest (v t))
  rw [hB, sub_zero, real_inner_self_eq_norm_sq] at he
  have hu := hder.norm_sq
  rw [he, neg_mul, neg_add_eq_sub] at hu
  exact hu

theorem free_energy_ae (h : D.SolvesFree hd ν f a b y n u) :
    ∀ᵐ t, t ∈ Icc a b → HasDerivAt (fun s => ‖u s‖ ^ 2)
      (2 * (f t (D.trialLift n (u t)) - ν * ‖(D.trialLift n (u t)).val.snd‖ ^ 2)) t := by
  filter_upwards [h.diff, h.test] with t hder htest ht
  exact test_energy (W := D.trial n) (G := D.Derivs (Point d))
    (fun z => (D.trialLift n z).val.snd) (fun z => f t (D.trialLift n z))
    (fun z => D.trilinear hd (D.trialLift n (u t)) (D.trialLift n (u t)) (D.trialLift n z))
    (D.trilinear_diag hd _ _) (hder ht) (htest ht)

theorem free_continuous (h : D.SolvesFree hd ν f a b y n u) :
    ContinuousOn u (Icc a b) := by
  exact h.ac.continuousOn.mono Icc_subset_uIcc

theorem trial_grad_norm_sq (n : ℕ) (z : D.trial n) :
    ‖(D.trialLift n z).val.snd‖ ^ 2 = ‖D.trialLift n z‖ ^ 2 - ‖z‖ ^ 2 := by
  rw [D.VGraph_norm_sq, D.trialLift_image]
  exact (add_sub_cancel_left _ _).symm

theorem free_gradient_continuous (h : D.SolvesFree hd ν f a b y n u) :
    ContinuousOn (fun t => ‖(D.trialLift n (u t)).val.snd‖ ^ 2) (Icc a b) := by
  simp only [D.trial_grad_norm_sq]
  have hc := D.free_continuous h
  exact (((D.trialLift n).continuous.comp_continuousOn hc).norm.pow 2).sub (hc.norm.pow 2)

/-- The viscous dissipation is exactly the Dirichlet energy. -/
theorem free_balance (h : D.SolvesFree hd ν f a b y n u)
    {c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s => f s (D.trialLift n (u s))) volume c t ∧
      ‖u t‖ ^ 2 + 2 * ν * (∫ s in c..t, ‖(D.trialLift n (u s)).val.snd‖ ^ 2) =
        ‖u c‖ ^ 2 + 2 * (∫ s in c..t, f s (D.trialLift n (u s))) := by
  have he := D.free_energy_ae h
  have hl := D.free_gradient_continuous h
  exact integrated_balance h.ac hl he hc ht

end NavierStokes.Domain
