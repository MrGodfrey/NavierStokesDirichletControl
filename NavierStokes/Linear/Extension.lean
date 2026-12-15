module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Positivity

/-!
# The dual extension step of the Hilbert uniqueness method

The space of test trajectories is merely a vector space. No
surjectivity, closed range or uniqueness is assumed of the observation.
-/

@[expose] public section

open InnerProductSpace
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Linear

variable {X H U : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : ℝ}

theorem represent (O : X →ₗ[ℝ] U) (F : X →ₗ[ℝ] ℝ)
    (hC : 0 ≤ C) (hf : ∀ x, ‖F x‖ ≤ C * ‖O x‖) :
    ∃ f : U, ‖f‖ ≤ C ∧ ∀ x, ⟪f,O x⟫ = F x := by
  obtain ⟨J,hJ⟩ := O.rangeRestrict.exists_rightInverse_of_surjective O.range_rangeRestrict
  have hj (u : LinearMap.range O) : O (J u) = u :=
    congrArg Subtype.val (LinearMap.congr_fun hJ u)
  let L : StrongDual ℝ (LinearMap.range O) :=
    (F.comp J).mkContinuous C (fun u => by
      rw [LinearMap.comp_apply]
      exact (hf _).trans_eq (by rw [hj];rfl))
  obtain ⟨G,hG,hn⟩ := exists_extension_norm_eq (LinearMap.range O) L
  refine ⟨(toDual ℝ U).symm G,?_,?_⟩
  · rw [(toDual ℝ U).symm.norm_map,hn]
    apply ContinuousLinearMap.opNorm_le_bound L hC
    intro u
    change ‖F (J u)‖ ≤ _
    exact (hf _).trans_eq (by rw [hj]; rfl)
  · intro x
    rw [toDual_symm_apply]
    refine (hG (O.rangeRestrict x)).trans ?_
    change F (J (O.rangeRestrict x)) = F x
    have he := hf (J (O.rangeRestrict x) - x)
    rw [map_sub,map_sub,hj,show (O.rangeRestrict x : U) = O x from rfl,
      sub_self,norm_zero,mul_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem observe_control (O : X →ₗ[ℝ] U) (Z : X →ₗ[ℝ] H)
    (hC : 0 ≤ C) (h : ∀ x, ‖Z x‖ ≤ C * ‖O x‖) (y : H) :
    ∃ f : U, ‖f‖ ≤ C * ‖y‖ ∧ ∀ x, ⟪f,O x⟫ = -⟪y,Z x⟫ := by
  let F : X →ₗ[ℝ] ℝ := -((innerSL ℝ y).toLinearMap.comp Z)
  apply represent O F (mul_nonneg hC (norm_nonneg y))
  intro x
  change ‖-⟪y,Z x⟫‖ ≤ _
  rw [norm_neg]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (h x)
    (norm_nonneg _)).trans_eq (by rw [← mul_assoc,mul_comm ‖y‖]))

end NavierStokes.Linear
