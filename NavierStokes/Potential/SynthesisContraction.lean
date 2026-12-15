module

public import NavierStokes.Potential.SynthesisPair
import Mathlib.Tactic.Ring

/-! # Contract the phase products to obtain the effective slip -/

@[expose] public section

open Set
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

abbrev WallTriple (d : ℕ) := Fin d → Fin d → Fin d → ℝ

def contractSlip (x : Point d) (i : Fin d) (Q : WallTriple d) : ℝ :=
  (-1/4 : ℝ) * ((∑ j, Q j i j) -
    D.wallN i x * (∑ k, D.wallN k x * ∑ j, Q j k j) + 2 * ∑ j, Q i j j)

theorem contractSlip_add (x : Point d) (i : Fin d) (Q R : WallTriple d) :
    D.contractSlip x i (Q+R) = D.contractSlip x i Q + D.contractSlip x i R := by
  simp only [contractSlip,Pi.add_apply,Finset.sum_add_distrib,mul_add]
  ring

theorem contractSlip_sum {ι : Type*} (s : Finset ι) (x : Point d) (i : Fin d) (Q : ι → WallTriple d) :
    D.contractSlip x i (∑ l ∈ s, Q l) = ∑ l ∈ s, D.contractSlip x i (Q l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contractSlip]
  | @insert l s hl ih => rw [Finset.sum_insert hl,Finset.sum_insert hl,contractSlip_add,ih]

def phasePotential (N : ℝ) (s : Point d → ℝ) (H : WallScalar d) : WallScalar d :=
  fun t => N⁻¹ • (s * H t)

def phaseSlip (N : ℝ) (s : Point d → ℝ) (H : WallScalar d) : WallComponents d :=
  D.slip (D.surfaceGrad (phasePotential N s H))

def pairSlip (N : ℝ) (H : WallScalar d) : WallComponents d :=
  ∑ l, (D.phaseSlip N (phaseSin N l) H + D.phaseSlip N (phaseCos N l) H)

theorem phaseSlip_eq (N : ℝ) (s : Point d → ℝ) (H : WallScalar d)
    (i : Fin d) (t : ℝ) (x : Point d) :
    D.phaseSlip N s H i t x =
      D.contractSlip x i (fun k p j => D.wallPairTerm N s (H t) k p j x) := by
  rw [phaseSlip,slip_apply]
  rfl

theorem pairSlip_eq (N : ℝ) (H : WallScalar d) (i : Fin d) (t : ℝ) (x : Point d) :
    D.pairSlip N H i t x =
      D.contractSlip x i (fun k p j => D.wallPairSum N (H t) k p j x) := by
  let T := fun (s : Point d → ℝ) k p j => D.wallPairTerm N s (H t) k p j x
  have he : (fun k p j => D.wallPairSum N (H t) k p j x) =
      ∑ l, (T (phaseSin N l) + T (phaseCos N l)) := by
    funext k p j
    simp only [wallPairSum,Finset.sum_apply,Pi.add_apply,T]
  rw [he,contractSlip_sum,pairSlip]
  simp only [Finset.sum_apply,Pi.add_apply,phaseSlip_eq,contractSlip_add,T]

variable {D} {x : Point d} {N : ℝ} {H : WallScalar d}

theorem pairSlip_expansion (hN : N ≠ 0) (hH : D.ScalarFamily H) (hx : x ∈ frontier D.carrier)
    (i : Fin d) (t : ℝ) :
    D.pairSlip N H i t x =
      -((4 - (d-1) : ℝ)/4) * H t x * D.wallDiff i (H t) x +
      (d : ℝ) * N⁻¹ ^ 2 * D.slip (D.surfaceGrad H) i t x := by
  let u := H t
  have hu : ContDiffOn ℝ ∞ u (closure D.carrier) := hH.spatial t
  let A := fun k => ∑ j, D.wallDiff j u x * D.wallDiff j (D.wallDiff k u) x
  let c := u x ^ 2 * ∑ j, D.wallDiff j (D.wallN j) x
  have he : (∑ k, D.wallN k x * ∑ j, D.wallPairSum N u j k j x) =
      -c + (d : ℝ) * N⁻¹ ^ 2 * (∑ k, D.wallN k x * A k) := by
    have hh (k) : D.wallN k x * (∑ j, D.wallPairSum N u j k j x) =
        (d-1 : ℝ) * u x * (D.wallN k x * D.wallDiff k u x) -
        c * (D.wallN k x * D.wallN k x) + (d : ℝ) * N⁻¹ ^ 2 * (D.wallN k x * A k) := by
      rw [wallPairSum_advection hN hu hx]
      unfold c A
      ring
    simp_rw [hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      wallN_dot_diff hx,wallN_unit hx,mul_zero,mul_one,zero_sub]
  rw [pairSlip_eq,contractSlip,slip_apply]
  simp only [surfaceGrad,tangential]
  change (-1/4 : ℝ) * ((∑ j, D.wallPairSum N u j i j x) -
    D.wallN i x * (∑ k, D.wallN k x * ∑ j, D.wallPairSum N u j k j x) +
    2 * ∑ j, D.wallPairSum N u i j j x) = _
  rw [he,wallPairSum_advection hN hu hx,wallPairSum_expansion hN hu hx]
  unfold A c u wallN
  ring

end NavierStokes.Domain
