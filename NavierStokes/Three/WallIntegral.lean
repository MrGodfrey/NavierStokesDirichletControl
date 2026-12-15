module

public import NavierStokes.Three.WallPoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second gain in thickness from integration of the envelope -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Three

open Domain Domain.TubeWidth Layers Linear Linear.Smoothing Strong

variable {D : Domain 3} (T : D.TubeWidth)
  {t A B κ δ a s : ℝ} {I : Set ℝ} {F : SpaceTime 3 → Point 3}

theorem density_integral (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ A B : ℝ}, 0 < δ → 0 ≤ A → 0 ≤ B →
      ∀ {L : Point 3 → SpaceTime 3 →L[ℝ] Point 3} {u v : Point 3 → Point 3},
        (∀ x ∈ D.carrier ∩ T.core, WallGradient T x A (L x)) →
        OuterSize T δ B u → LayerSize T κ δ B v →
        |∫ x, density (L x) (u x) (v x) ∂D.bulk| ≤ C * A * (B^2 * δ^2) := by
  obtain ⟨K,hK,hk⟩ := depth_le_dist T
  obtain ⟨M,hM,hm⟩ := D.envelope_mass hκ
  obtain ⟨N,hN,hn⟩ := D.envelope_mass (half_pos hκ)
  refine ⟨4*(M+K*(2/κ)*N),by positivity,?_⟩
  intro δ A B hδ hA hB L u v hl hu hv
  let g := fun x => δ * envelope D κ δ x +
    K * ((2/κ)*δ) * envelope D (κ/2) δ x
  have hi (c) : Integrable (envelope D c δ) D.bulk :=
    ((D.envelope_continuous c δ).continuousOn.integrableOn_compact D.compact_closure
      ).mono_set subset_closure
  have h₁ := (hi κ).const_mul δ
  have h₂ := (hi (κ/2)).const_mul (K * ((2/κ)*δ))
  have h : Integrable g D.bulk := h₁.add h₂
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.const_mul (4*A*B^2)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    by_cases hcore : x ∈ T.core
    · have hx' := show x ∈ D.carrier ∩ T.core from ⟨hx,hcore⟩
      apply (density_bound hA hB hκ hδ hx' (hl x hx') hu hv).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul]
      apply add_le_add le_rfl
      apply (mul_le_mul_of_nonneg_right (hk _ hx') (Real.exp_pos _).le).trans
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (D.envelope_distance hκ hδ x) hK
    rw [hv.off x hcore]
    have hg : 0 ≤ g x := add_nonneg (mul_nonneg hδ.le (Real.exp_pos _).le)
      (mul_nonneg (by positivity) (Real.exp_pos _).le)
    simpa [density,show L x (0,0) = 0 from map_zero (L x)] using mul_nonneg (by positivity : 0 ≤ 4*A*B^2) hg
  · rw [integral_const_mul]
    unfold g
    rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hm δ hδ) hδ.le)
      (mul_le_mul_of_nonneg_left (hn δ hδ) (by positivity))) (by positivity)).trans_eq ?_
    ring

theorem stress_density {v : D.VGraph} {U Z : D.Velocity} {u l : Point 3 → Point 3}
    {L : Point 3 → SpaceTime 3 →L[ℝ] Point 3}
    (hA : 0 ≤ A) (ha : ∀ i, ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤ A)
    (hv : ∀ i, ∀ᵐ x ∂D.bulk, v.val.snd i x = L x (0,axis i))
    (hu : ⇑U =ᵐ[D.bulk] u) (hz : ⇑Z =ᵐ[D.bulk] u+l) :
    stress v Z Z - stress v U U =
      ∫ x, density (L x) (u x) (l x) ∂D.bulk := by
  unfold stress
  rw [← integral_finsetSum _ (fun i _ => (stress_row hA i (ha i) Z Z).1),
    ← integral_finsetSum _ (fun i _ => (stress_row hA i (ha i) U U).1),
    ← integral_sub (integrable_finsetSum _ (fun i _ => (stress_row hA i (ha i) Z Z).1))
      (integrable_finsetSum _ (fun i _ => (stress_row hA i (ha i) U U).1))]
  apply integral_congr_ae
  filter_upwards [hu,hz,ae_all_iff.mpr hv] with x hx hy he
  have hh (a b : Point 3) :
      (∑ i, a i * ⟪L x (0,axis i),b⟫) = ⟪L x (0,a),b⟫ := by
    let G := L x ∘L ContinuousLinearMap.inr ℝ ℝ (Point 3)
    change (∑ i, a i * ⟪G (axis i),b⟫) = ⟪G a,b⟫
    conv_rhs => rw [← sum_axis a,map_sum,sum_inner]
    simp only [map_smul,real_inner_smul_left]
  simp only [stressRow,hx,hy,he,hh,Pi.add_apply,density]
  rw [show ((0:ℝ),u x + l x) = (0,u x) + (0,l x) by simp,map_add,inner_add_left,
    inner_add_right,inner_add_right]
  abel

end NavierStokes.Three
