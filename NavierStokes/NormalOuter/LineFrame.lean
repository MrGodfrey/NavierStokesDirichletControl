module

public import NavierStokes.NormalOuter.LinePole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shared constants for the two radial coefficients and their operators -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


structure Frame (T : D.TubeWidth) (J : Set ℝ) (l : ℕ) (B : ℝ)
    (U F : SpaceTime d → Point d) : Prop where
  front : Wall T J (l+1) B (front T F)
  back : Wall T J (l+1) B (back T F)
  front₁ : Wall T J (l+1) B (first T U (NormalLine.front T F))
  back₁ : Wall T J (l+1) B (first T U (NormalLine.back T F))
  front₀ : Wall T J l B (zeroth U (NormalLine.front T F))
  back₀ : Wall T J l B (zeroth U (NormalLine.back T F))

theorem frames (T : D.TubeWidth) (l : ℕ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {U F : SpaceTime d → Point d} {B : ℝ} {k : ℕ},
      IsCompact J → ContDiff ℝ ∞ U → NormalOuter.BoundOn D J k U M →
      0 ≤ B → l+4 ≤ k → Active D J k F B → Frame T J l (C*B) U F := by
  obtain ⟨A,hA,ha⟩ := weights T (l+2)
  obtain ⟨L,hL,hl⟩ := first_bounds T (l+1) hM
  let K := 1+d+NormalOuter.mixCost l M
  have hK : 0 ≤ K := by unfold K NormalOuter.mixCost; positivity
  let C := A+L*A+K*A
  have h₀ := mul_nonneg hL hA
  have h₁ := mul_nonneg hK hA
  refine ⟨C,by unfold C; positivity,?_⟩
  intro J U F B k hj hu hb hB hk hf
  have hU : NormalOuter.BoundOn D J (l+1) U M :=
    fun t ht x hx => (hb t ht x hx).lower (by omega)
  obtain ⟨hw,hv⟩ := ha hB (hf.lower (by omega))
  have hg {G : SpaceTime d → Point d} (h : Wall T J (l+2) (A*B) G) :
      Wall T J (l+1) (C*B) G ∧ Wall T J (l+1) (C*B) (first T U G) ∧
      Wall T J l (C*B) (zeroth U G) := by
    refine ⟨(h.lower (by omega)).mono (mul_le_mul_of_nonneg_right (by unfold C; linarith) hB),
      (hl hj hu hU (by positivity) h).mono ?_, (h.zeroth hj hu hU hM (by positivity)).mono ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold C; linarith) hB
    · change K*(A*B) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold C; linarith) hB
  exact ⟨(hg hw).1,(hg hv).1,(hg hw).2.1,(hg hv).2.1,(hg hw).2.2,(hg hv).2.2⟩

end NavierStokes.BoundaryDirection.NormalLine
