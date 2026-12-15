module

public import NavierStokes.BoundaryDirection.LinearCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear normal-control step on a shrinking window

The constants, support patch, derivative orders and powers are fixed before the interval, initial state and two small parameters. The complete strong state has the synthesized trace and is homogeneous throughout the final subinterval.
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

variable [NeZero d] {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
  [Fintype (Index D z)]

set_option maxHeartbeats 1100000 in
theorem Patch.linear_step (S : Patch T z Γ) (B : Background d) (hd : d = 2 ∨ d = 3)
    (p q : ℝ) (k : ℕ) :
    ∃ K : Set (Point d), IsCompact K ∧ K ⊆ S.inner ∧
    ∃ (κ : ℕ) (N : ℕ → ℕ) (c C : ℝ) (j : ℕ), k ≤ κ ∧ c ∈ Ioc 0 (1/12) ∧ 1 ≤ C ∧
      ∀ a h, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 → ∀ x : D.VGraph,
      ∀ r, 0 < r → ‖x‖ ≤ r → ∀ σ : ℝ, ∀ hσ : 0 < σ, σ ≤ c*h →
      ∀ hs : σ ≤ h/12, ∃ u e G, Step D B K a h σ x u e G (Real.exp (C*(h^4)⁻¹)*r) N ∧
        ∃ H : Family S (Window.shrinking a hσ hs) G κ
          (Real.sqrt r * (Real.exp (C*(h^4)⁻¹)*σ⁻¹^j)) (r*σ),
        Nonempty (LinearStep D B a h σ x G H.error k
          (Real.exp (C*(h^4)⁻¹)*r*σ⁻¹) (Real.exp (C*(h^4)⁻¹)*r*Real.sqrt σ)
          (Real.exp (C*(h^4)⁻¹)*r*σ⁻¹^j)) := by
  obtain ⟨K,hK,hK',c,M,N,hc,hM,hm⟩ := smooth_decomposed B hd S.open_wall p q
  let κ := 3*k+2*d+4
  obtain ⟨L,l,j,hL,hl⟩ := S.synthesis_step κ N p q
  obtain ⟨A,n,hA,ha⟩ := S.apply_linear B hd p q k N
  obtain ⟨C,hC,hb⟩ := common_cost M A L l
  refine ⟨K,hK,hK',κ,N,c,C,max j n,by unfold κ; omega,hc,hC,?_⟩
  intro a h hp hq hh x r hr hx σ hσ hσ' hs
  have ht := hh.2
  have hi := (one_le_inv₀ hσ).mpr (by linarith)
  let R := Real.exp (M*(h^4)⁻¹)
  let P := Real.exp (C*(h^4)⁻¹)
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  have hP : 0 ≤ P := (Real.exp_pos _).le
  obtain ⟨u,e,G,H₀,hw⟩ := hm a h hp hq hh x r hx σ hσ hσ'
  obtain ⟨H⟩ := hl H₀ hK' hp hq hr hR hσ hs (by linarith)
  obtain ⟨Z⟩ := ha H₀ hσ hs H hw hp hq ht hr.le hR
  obtain ⟨h₁,h₂⟩ := hb h hh
  have h₃ := (le_mul_of_one_le_left (zero_le_one.trans hR) hA).trans h₁
  have h₄ : A*(R*r) ≤ P*r := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ hr.le
  have h₅ : Real.sqrt r * (L * R^l * σ⁻¹^j) ≤ Real.sqrt r * (P * σ⁻¹^(max j n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h₂ (pow_le_pow_right₀ hi (le_max_left _ _))
      (by positivity) hP) (Real.sqrt_nonneg _)
  refine ⟨u,e,G,widen_step H₀ hσ (mul_le_mul_of_nonneg_right h₃ hr.le),
    H.widen h₅,⟨Z.enlarge (mul_le_mul_of_nonneg_right h₄ (by positivity))
      (mul_le_mul_of_nonneg_right h₄ (Real.sqrt_nonneg _)) ?_⟩⟩
  exact mul_le_mul h₄ (pow_le_pow_right₀ hi (le_max_right _ _)) (by positivity)
    (mul_nonneg hP hr.le)

end NavierStokes.BoundaryDirection
