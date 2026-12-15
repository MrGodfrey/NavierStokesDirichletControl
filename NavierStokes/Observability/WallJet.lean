module

public import NavierStokes.Observability.Frozen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Uniform bounds on the wall jet of the frozen multiplier

After freezing λ all wall quantities are controlled by constants
independent of r. The normal derivative of the phase is bounded below
by a fixed positive multiple of r.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {W : Set (Point d)} {F : D.SpatialWeight W} {η : Point d → ℝ}
    {δ L r M : ℝ}

/-- Coefficient in front of −∇η on the wall, before multiplying by r. -/
def normalScale (L : ℝ) := L * β L 0

theorem normalScale_large (hL : 8 ≤ L) : 1 ≤ normalScale L :=
  one_le_mul_of_one_le_of_one_le (by linarith)
    (β_bounds hL (left_mem_Icc.mpr zero_le_one)).1

theorem shift_linear (η : Point d → ℝ) (δ L r : ℝ) :
    shifted η δ L r 2 1 = fun x => r * shifted η δ L 1 2 1 x := by
  funext x
  simp only [shifted,adjust,weight,q_mid,X]
  ring

theorem phase_wall (hη : ContDiff ℝ ∞ η) (L r : ℝ) {x n : Point d} (hx : η x = 0)
    {c : ℝ} (hc : gradient η x = -c • n) :
    gradient (phase η L r 2 1) x = (r * normalScale L * c) • n := by
  simp only [phase_grad hη,weight,hx,q_mid,X,hc,smul_smul,normalScale]
  congr 1
  ring

namespace SpatialBounds

variable (B : SpatialBounds F)

/-- Upper bounds for the shift and its normal derivative together with
a lower bound for the slope of η. -/
structure WallJet (L M : ℝ) : Prop where
  large : 1 ≤ M
  scale : normalScale L ≤ M
  atWall : ∀ x ∈ frontier D.carrier, ∃ c : ℝ, 1 / M ≤ c ∧
    gradient F.f x = -c • D.normal x ∧
    |shifted F.f B.δ L 1 2 1 x| ≤ M ∧
    ‖fderiv ℝ (shifted F.f B.δ L 1 2 1) x‖ ≤ M

theorem wallJet_exists (hW : W ⊆ D.carrier) (L : ℝ) : ∃ M : ℝ, B.WallJet L M := by
  let h := shifted F.f B.δ L 1 2 1
  have hh := (shifted_regular F.smooth B.δ L 1 2).slice midpoint
  have hc : Continuous (fun x => |h x| + ‖fderiv ℝ h x‖) :=
    hh.continuous.abs.add (hh.continuous_fderiv (by simp)).norm
  obtain ⟨K,hK⟩ := D.compact_closure.exists_bound_of_continuousOn hc.continuousOn
  let M := max (max 1 (normalScale L)) (max (1 / B.m) K)
  have hM : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hm : 1 / M ≤ B.m := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hM),mul_comm,← div_le_iff₀ B.small.1]
    exact (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨M,hM,(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro x hx
  obtain ⟨c,hc',hderiv⟩ := F.deriv x hx
  have he : gradient F.f x = -c • D.normal x := by
    apply ext_inner_right ℝ
    intro v
    rw [real_inner_smul_left,inner_gradient_left,hderiv]
  have hx' := (show x ∈ closure D.carrier \ D.carrier by rwa [← D.isOpen.frontier_eq])
  have ha := B.away x ⟨hx'.1,fun hw => hx'.2 (hW hw)⟩
  rw [dot_self,he,norm_smul,D.normal_unit hx,mul_one,Real.norm_eq_abs,sq_abs,neg_sq] at ha
  have hle : B.m ≤ c := by
    by_cases h₁ : 1 ≤ c
    · exact B.small.2.trans h₁
    exact ha.trans (by nlinarith)
  have hu : |h x| + ‖fderiv ℝ h x‖ ≤ M :=
    (le_abs_self _).trans ((hK x hx'.1).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  exact ⟨c,hm.trans hle,he,(le_add_of_nonneg_right (norm_nonneg _)).trans hu,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hu⟩

end SpatialBounds

end NavierStokes.Observability.Heat
