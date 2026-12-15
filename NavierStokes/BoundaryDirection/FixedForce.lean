module

public import NavierStokes.BoundaryDirection.WaveEstimate
public import NavierStokes.BoundaryDirection.Transfer
public import NavierStokes.NormalOuter.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the load of a finite wave on a fixed interval -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Remainder Linear Linear.Boundary.Entry Strong NormalWave Real

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {a b s t δ ε B M C κ : ℝ}
  {z : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {W : Window a b} {Y P : Pair d} {k n : ℕ} {H : Family S W Y.U.uncurry k B ε}
  {y : D.VGraph}

namespace WaveEstimate

variable {J : Set ℝ} {U E : SpaceTime d → Point d}
  (A : WaveEstimate D J k C δ U E)

def load : NavierStokes.Force d := NormalOuter.run δ A.R₁ + A.R₂

theorem load_smooth : ContDiff ℝ ∞ A.load :=
  (NormalOuter.run_smooth A.linear δ).add A.higher

theorem load_zero : Quiet D J A.load := by
  intro t ht x hx
  change A.R₁ (t/δ^2) (t,x) + A.R₂ (t,x) = 0
  rw [A.off₁ _ _ ht x hx,A.off₂ _ ht x hx,zero_add]

theorem load_norm (hδ : δ ∈ Ioc 0 1) (hC : 0 ≤ C) (t : ℝ) :
    lpNorm (sectionAt A.load t) 2 D.bulk ≤ (C + C^2)*(√δ)⁻¹ := by
  have hs : √δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ.2
  have hi : 1 ≤ (√δ)⁻¹ := (one_le_inv₀ (sqrt_pos.2 hδ.1)).2 hs
  have hf := D.continuous_mem_bulk (section_smooth (NormalOuter.run_smooth A.linear δ) t).continuous
  have he : lpNorm (sectionAt (NormalOuter.run δ A.R₁) t) 2 D.bulk ≤ C := by
    have h := A.bound t (t/δ^2) 0 (Nat.zero_le k)
    simp only [iteratedDeriv_zero] at h
    exact h
  rw [add_mul]
  exact (lpNorm_add_le (g := sectionAt A.R₂ t) hf (by norm_num)).trans
    (add_le_add (he.trans (le_mul_of_one_le_right hC hi)) (A.norm₂ t))

theorem load_weight (hδ : δ ∈ Ioc 0 1) (hC : 0 ≤ C) (t : ℝ) :
    lpNorm (fun x => D.wallDist x • A.load (t,x)) 2 D.bulk ≤ (C + C^2)*√δ := by
  have hs : √δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ.2
  have hd : δ ≤ √δ := by nlinarith [Real.sq_sqrt hδ.1.le,Real.sqrt_nonneg δ]
  have hf := D.continuous_mem_bulk (D.continuous_wallDist.smul
    (section_smooth (NormalOuter.run_smooth A.linear δ) t).continuous)
  rw [add_mul]
  simp only [load,Pi.add_apply,smul_add]
  exact (lpNorm_add_le (g := fun x => D.wallDist x • A.R₂ (t,x)) hf (by norm_num)).trans
    (add_le_add ((A.weighted₁ t).trans (mul_le_mul_of_nonneg_left hd hC)) (A.weighted₂ t))

end WaveEstimate
end NavierStokes.BoundaryDirection
