module

public import NavierStokes.BoundaryDirection.SmoothFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Signed synthesis without variable square roots

For a normal actuator the two phases with opposite directions have
opposite leading drifts. Distinct odd temporal frequencies separate
them exactly, and polarization replaces a signed coefficient by the
difference of two squares.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {x z : Point d}
    [Fintype (Index D z)]

def denom (n : ℕ) : ℝ := 2 * Real.sqrt (2 * n)

theorem denom_pos {n : ℕ} (hn : 0 < n) : 0 < denom n := by unfold denom; positivity

def signed (n : ℕ) (c r : ℝ) : ℝ := c * (Real.sqrt (denom n)/2) * (r+1)

theorem signed_sq {n : ℕ} (hn : 0 < n) (c r : ℝ) :
    signed n c r ^ 2 / denom n = (c^2/4)*(r+1)^2 := by
  have ho := denom_pos hn
  rw [signed,mul_pow,mul_pow,div_pow,Real.sq_sqrt ho.le]
  field_simp
  ring

def amplitude (S : Frame T z) (m : Mode D z) (χ : SpaceTime d → ℝ)
    (g : SpaceTime d → Point d) (p : SpaceTime d) : ℝ :=
  signed (frequency m) (χ p) (if m.2 then S.coeff m.1 p.2 (g p) else -S.coeff m.1 p.2 (g p))

theorem amplitude_smooth (S : Frame T z) (m : Mode D z)
    {χ : SpaceTime d → ℝ} {g : SpaceTime d → Point d}
    (hχ : ContDiff ℝ ∞ χ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (amplitude S m χ g) := by
  have hh := ((S.smooth m.1).comp contDiff_snd).clm_apply hg
  have hv : ContDiff ℝ ∞ (fun p => if m.2 then S.coeff m.1 p.2 (g p)
      else -S.coeff m.1 p.2 (g p)) := by
    by_cases h : m.2 = true
    · simpa [h] using hh
    simpa [h] using hh.neg
  exact (hχ.mul contDiff_const).mul (hv.add contDiff_const)

theorem amplitude_support (S : Frame T z) (m : Mode D z)
    (χ : SpaceTime d → ℝ) (g : SpaceTime d → Point d) :
    tsupport (amplitude S m χ g) ⊆ tsupport χ := by
  apply closure_mono
  intro p hp
  exact fun h => hp (by simp [amplitude,signed,show χ p = 0 from h])

def leading (S : Frame T z) (m : Mode D z) (χ : SpaceTime d → ℝ)
    (g : SpaceTime d → Point d) (p : SpaceTime d) : Point d :=
  (amplitude S m χ g p ^ 2 / denom (frequency m)) • direction D (orient m) p.2

theorem leading_pair (S : Frame T z) (i : Index D z) (χ : SpaceTime d → ℝ)
    (g : SpaceTime d → Point d) (p : SpaceTime d) :
    ∑ b : Bool, leading S (i,b) χ g p =
      χ p ^ 2 • (S.coeff i p.2 (g p) • direction D (axisDir i) p.2) := by
  rw [Fintype.sum_bool]
  simp only [leading,amplitude,orient,ite_true,Bool.false_eq_true,ite_false,direction_neg,
    signed_sq (frequency_pos _)]
  module

theorem synthesis (S : Frame T z) {χ : SpaceTime d → ℝ}
    {g : SpaceTime d → Point d} {p : SpaceTime d}
    (hx : p.2 ∈ frontier D.carrier) (htan : ⟪D.normal p.2,g p⟫ = 0)
    (hs : g p ≠ 0 → p.2 ∈ S.area ∧ χ p = 1) :
    ∑ m : Mode D z, leading S m χ g p = g p := by
  rw [Fintype.sum_prod_type]
  simp_rw [leading_pair]
  by_cases he : g p = 0
  · simp [he]
  rw [← Finset.smul_sum,S.represent _ hx (hs he).1 _ htan,(hs he).2,one_pow,one_smul]

end NavierStokes.BoundaryDirection
