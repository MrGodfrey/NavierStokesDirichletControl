module

public import NavierStokes.Potential.SynthesisPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact phase cancellation for the products in the slip -/

@[expose] public section

open Set
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x : Point d} {N : ℝ}
  {s c u : Point d → ℝ} {l : Fin d}

private theorem rotate (s c a b v w : ℝ) (h : s^2+c^2 = 1) :
    (c*a+s*b)*(c*v+s*w) + (-s*a+c*b)*(-s*v+c*w) = a*v + b*w := by
  calc
    _ = (s^2+c^2)*(a*v+b*w) := by ring
    _ = _ := by rw [h,one_mul]

def wallPairTerm (D : Domain d) (N : ℝ) (s u : Point d → ℝ)
    (k i j : Fin d) (x : Point d) : ℝ :=
  D.wallDiff k (N⁻¹ • (s*u)) x *
    D.wallDiff j (D.wallDiff i (N⁻¹ • (s*u))) x

theorem PhasePair.product (h : D.PhasePair N l s c) (hN : N ≠ 0)
    (hu : ContDiffOn ℝ ∞ u (closure D.carrier)) (hx : x ∈ closure D.carrier) (k i j : Fin d) :
    D.wallPairTerm N s u k i j x + D.wallPairTerm N c u k i j x =
      u x * D.wallDiff j u x * (D.wallP k l x * D.wallP i l x) +
      u x * D.wallDiff i u x * (D.wallP k l x * D.wallP j l x) -
      u x * D.wallDiff k u x * (D.wallP j l x * D.wallP i l x) +
      u x ^ 2 * (D.wallP k l x * D.wallDiff j (D.wallP i l) x) +
      N⁻¹ ^ 2 * (D.wallDiff k u x * D.wallDiff j (D.wallDiff i u) x) := by
  rw [wallPairTerm,wallPairTerm,h.first hN hu hx,h.second hN hu hx,
    h.quarter.first hN hu hx,h.quarter.second hN hu hx,Pi.neg_apply]
  have r := rotate (s x) (c x) (u x * D.wallP k l x) (N⁻¹ * D.wallDiff k u x)
    (D.wallDiff j u x * D.wallP i l x + u x * D.wallDiff j (D.wallP i l) x +
      D.wallP j l x * D.wallDiff i u x)
    (N⁻¹ * D.wallDiff j (D.wallDiff i u) x - N * D.wallP j l x * u x * D.wallP i l x)
    (h.circle x)
  refine Eq.trans ?_ (r.trans ?_)
  · ring
  · field_simp
    ring

def wallPairSum (D : Domain d) (N : ℝ) (u : Point d → ℝ) (k i j : Fin d) (x : Point d) : ℝ :=
  ∑ l, (D.wallPairTerm N (phaseSin N l) u k i j x +
    D.wallPairTerm N (phaseCos N l) u k i j x)

theorem wallPairSum_eq (hN : N ≠ 0) (hu : ContDiffOn ℝ ∞ u (closure D.carrier))
    (hx : x ∈ frontier D.carrier) (k i j : Fin d) :
    D.wallPairSum N u k i j x =
      u x * D.wallDiff j u x * D.wallP k i x +
      u x * D.wallDiff i u x * D.wallP k j x -
      u x * D.wallDiff k u x * D.wallP j i x +
      u x ^ 2 * (-(D.wallN i x * D.wallDiff j (D.wallN k) x)) +
      (d : ℝ) * (N⁻¹ ^ 2 * (D.wallDiff k u x * D.wallDiff j (D.wallDiff i u) x)) := by
  unfold wallPairSum
  simp_rw [fun l => (phase_pair D N l).product hN hu (frontier_subset_closure hx) k i j,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    wallP_square hx,wallP_dot_deriv hx]
  simp [nsmul_eq_mul]
  ring

theorem wallPairSum_advection (hN : N ≠ 0) (hu : ContDiffOn ℝ ∞ u (closure D.carrier))
    (hx : x ∈ frontier D.carrier) (i : Fin d) :
    ∑ j, D.wallPairSum N u j i j x =
      (d-1 : ℝ) * u x * D.wallDiff i u x -
      D.wallN i x * (u x ^ 2 * ∑ j, D.wallDiff j (D.wallN j) x) +
      (d : ℝ) * N⁻¹ ^ 2 * ∑ j, D.wallDiff j u x * D.wallDiff j (D.wallDiff i u) x := by
  have e (j : Fin d) : D.wallPairSum N u j i j x =
      u x * D.wallDiff i u x * D.wallP j j x -
      D.wallN i x * u x ^ 2 * D.wallDiff j (D.wallN j) x +
      (d : ℝ) * N⁻¹ ^ 2 * (D.wallDiff j u x * D.wallDiff j (D.wallDiff i u) x) := by
    rw [wallPairSum_eq hN hu hx]; ring
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,wallP_trace hx]
  ring

theorem wallPairSum_expansion (hN : N ≠ 0) (hu : ContDiffOn ℝ ∞ u (closure D.carrier))
    (hx : x ∈ frontier D.carrier) (i : Fin d) :
    ∑ j, D.wallPairSum N u i j j x =
      (2 - (d-1) : ℝ) * u x * D.wallDiff i u x +
      (d : ℝ) * N⁻¹ ^ 2 * ∑ j, D.wallDiff i u x * D.wallDiff j (D.wallDiff j u) x := by
  have e (j : Fin d) : D.wallPairSum N u i j j x =
      2 * u x * (D.wallP i j x * D.wallDiff j u x) -
      u x * D.wallDiff i u x * D.wallP j j x -
      u x ^ 2 * (D.wallN j x * D.wallDiff j (D.wallN i) x) +
      (d : ℝ) * N⁻¹ ^ 2 * (D.wallDiff i u x * D.wallDiff j (D.wallDiff j u) x) := by
    rw [wallPairSum_eq hN hu hx]; ring
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    wallP_trace hx,wallP_diff hx,wallN_dot_diff hx]
  ring

end NavierStokes.Domain
