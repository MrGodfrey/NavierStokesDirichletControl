module

public import NavierStokes.Three.ExteriorCone
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


namespace Exterior

variable [Fintype ι] (M : Exterior D Q ι) (T : D.TubeWidth) (P : AxisData D)

theorem restore_system (δ : ℝ) (w : ι → ℝ) :
    P.restore δ ((synthesis (M.leftColumn T P) + δ • synthesis (M.rightColumn T P)) w) =
      ∑ i, w i • M.profileMoment T δ i := by
  rw [add_apply,smul_apply,synthesis_apply,synthesis_apply,Finset.smul_sum,← Finset.sum_add_distrib,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm δ (w i),← smul_add,map_smul,M.restore_column]

structure Solver (δ R : ℝ) where
  L : Moment →L[ℝ] (ι → ℝ)
  c : ι → ℝ
  bound : ‖L‖ ≤ R
  lower : ∀ i, 1 ≤ c i
  upper : ∀ i, c i ≤ R
  solve : ∀ (w : Moment) (a : ℝ), (∑ i, (L w i + a * c i) • M.profileMoment T δ i) =
    -(δ • w)

set_option synthInstance.maxHeartbeats 120000 in
theorem scale_bound {δ : ℝ} (hd : δ ∈ Icc (0:ℝ) 1) :
    ‖P.scale δ‖ ≤ 1 + ‖P.proj‖ := by
  have hP := norm_nonneg P.proj
  apply (P.scale δ).opNorm_le_bound (by positivity)
  intro w
  rw [AxisData.scale,add_apply,smul_apply,smul_apply,ContinuousLinearMap.id_apply]
  apply (norm_add_le (δ • w) ((1-δ) • P.proj w)).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd.1,
    abs_of_nonneg (sub_nonneg.mpr hd.2),add_mul,one_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hd.2)
    ((mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hd.1)).trans (P.proj.le_opNorm w))

set_option maxHeartbeats 600000 in
theorem solver_exists (h : M.FullCone P) :
    ∃ d R : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 ≤ R ∧
      ∀ δ ∈ Ioc 0 d, Nonempty (M.Solver T δ R) := by
  let F := synthesis (M.leftColumn T P)
  let E := synthesis (M.rightColumn T P)
  obtain ⟨hf,c,hc,hc'⟩ := data_of_cone F (h T)
  obtain ⟨L,hL⟩ := right_inverse_of_surjective F hf
  obtain ⟨r,m,hr,hm,hdep⟩ := stable_dependency F E L hL c hc
    (fun i => zero_lt_one.trans_le (hc' i))
  let K := 1 + ‖P.proj‖
  let R := max (2*‖L‖*|K|) (m⁻¹*(‖c‖+m))
  refine ⟨min (r/2) 1,R,by positivity,min_le_right _ _,by unfold R; positivity,?_⟩
  intro δ hδ
  have hd : ‖δ‖ < r := by
    rw [Real.norm_eq_abs,abs_of_pos hδ.1]
    exact (hδ.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hdep δ hd
  let A := -(adjusted E L δ).comp (P.scale δ)
  let z := m⁻¹ • dependency E L c δ
  refine ⟨⟨A,z,?_,?_,?_,?_⟩⟩
  · unfold A
    erw [norm_neg ((adjusted E L δ).comp (P.scale δ))]
    apply (ContinuousLinearMap.opNorm_comp_le (adjusted E L δ) (P.scale δ)).trans
    exact (mul_le_mul h₂ ((scale_bound P ⟨hδ.1.le,hδ.2.trans (min_le_right _ _)⟩).trans (le_abs_self _))
      (norm_nonneg (P.scale δ)) (by positivity)).trans (le_max_left _ _)
  · intro i
    change 1 ≤ m⁻¹ * dependency E L c δ i
    rw [le_inv_mul_iff₀ hm,mul_one]
    exact h₄ i
  · intro i
    change m⁻¹ * dependency E L c δ i ≤ _
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((norm_le_pi_norm (dependency E L c δ) i).trans h₅)) (by positivity)).trans (le_max_right _ _)
  intro w a
  change (∑ i, (A w + a • z) i • M.profileMoment T δ i) = _
  rw [← M.restore_system T P]
  change P.restore δ ((F + δ • E) (-(adjusted E L δ (P.scale δ w)) +
    a • m⁻¹ • dependency E L c δ)) = _
  rw [map_add,map_neg,map_smul,map_smul,h₁,h₃,smul_zero,smul_zero,add_zero,map_neg,
    P.restore_scale]

end Exterior

end NavierStokes.Three
