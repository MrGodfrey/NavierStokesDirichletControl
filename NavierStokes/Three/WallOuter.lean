module

public import NavierStokes.Three.WallCapture
public import NavierStokes.Three.Data
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sizes of the fixed exterior modes near the boundary -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Distributions

namespace NavierStokes.Three

open Domain Domain.TubeWidth Linear Linear.Smoothing Stress Stress.Line Stress.Osc

variable {D : Domain 3} {Q : Set (Point 3)} {T : D.TubeWidth}
  {ι J : Type} {I : Set ℝ} {k : ℕ} {B C κ δ : ℝ}

namespace OuterSize

variable {u v : Point 3 → Point 3}

theorem mono (hu : OuterSize T δ B u) (hδ : 0 ≤ δ) (hb : B ≤ C) :
    OuterSize T δ C u := by
  refine ⟨fun x hx => (hu.size x hx).trans hb,fun x hx => (hu.normal x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hb (add_nonneg hδ (T.depth_pos (T.core_subset hx.2) hx.1).le)

theorem add (hu : OuterSize T δ B u) (hv : OuterSize T δ C v) :
    OuterSize T δ (B+C) (u+v) := by
  refine ⟨fun x hx => (norm_add_le _ _).trans (add_le_add (hu.size x hx) (hv.size x hx)),?_⟩
  intro x hx
  rw [Pi.add_apply,inner_add_right,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hu.normal x hx) (hv.normal x hx))

theorem smul (hu : OuterSize T δ C u) {r : ℝ} (hr : ‖r‖ ≤ B) :
    OuterSize T δ (C*B) (r • u) := by
  constructor
  · intro x hx
    rw [Pi.smul_apply,norm_smul,mul_comm]
    exact mul_le_mul (hu.size _ hx) hr (norm_nonneg _) ((norm_nonneg _).trans (hu.size _ hx))
  intro x hx
  rw [Pi.smul_apply,real_inner_smul_right,abs_mul]
  rw [Real.norm_eq_abs] at hr
  rw [mul_comm C B,mul_assoc]
  exact mul_le_mul hr (hu.normal _ hx) (abs_nonneg _) ((abs_nonneg _).trans hr)

theorem sum [Fintype ι] {u : ι → Point 3 → Point 3} {c : ι → ℝ}
    (hu : ∀ i, OuterSize T δ (c i) (u i)) :
    OuterSize T δ (∑ i, c i) (fun x => ∑ i, u i x) := by
  refine ⟨fun x hx => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (hu i).size x hx)),?_⟩
  intro x hx
  rw [inner_sum,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hu i).normal _ hx)

end OuterSize

theorem LayerSize.mono {u : Point 3 → Point 3} (hu : LayerSize T κ δ B u)
    (hδ : 0 ≤ δ) (hb : B ≤ C) : LayerSize T κ δ C u :=
  ⟨hu.off,fun x hx => (hu.size x hx).trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le),
    fun x hx => (hu.normal x hx).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) hδ)⟩

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth)

theorem b_cont (i : ι × Bool) : ContinuousOn (M.b T i) (closure D.carrier) :=
  (T.repair_solenoidal (M.load i).smooth.contDiffOn (M.load i).flux).smooth.continuousOn

theorem mode_size (i : ι × Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, δ ∈ Ioc 0 1 →
      OuterSize T δ C (fun x => M.A i x + δ • M.b T i x) := by
  obtain ⟨A,ha⟩ := D.compact_closure.exists_bound_of_continuousOn (M.smooth i).continuous.continuousOn
  obtain ⟨B,hb⟩ := D.compact_closure.exists_bound_of_continuousOn (M.b_cont T i)
  obtain ⟨C,hc⟩ := D.compact_closure.exists_bound_of_continuousOn
    ((M.smooth i).continuous_fderiv (by simp)).continuousOn
  let R := |A| + |B| + |C|
  have hA : A ≤ |A| := le_abs_self _
  have hB : B ≤ |B| := le_abs_self _
  have hC : C ≤ |C| := le_abs_self _
  refine ⟨R,by unfold R; positivity,?_⟩
  intro δ hδ
  constructor
  · intro x hx
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hδ.1.le]
    have hn := (mul_le_of_le_one_left (norm_nonneg (M.b T i x)) hδ.2).trans (hb x (subset_closure hx))
    unfold R
    linarith [ha _ (subset_closure hx),abs_nonneg C]
  intro x hx
  let z : T.Sample univ := ⟨δ,0,x,hδ.1,hδ.2,mem_univ _,hx.1,hx.2⟩
  have ht := z.travel (Y := M.A i) (C := C) (fun y _ => (M.smooth i).differentiable (by simp) y)
    (fun y hy => hc y hy.2)
  have hv := abs_real_inner_le_norm (T.inward x) (M.A i x - M.A i (T.foot x))
  have hw := abs_real_inner_le_norm (T.inward x) (M.b T i x)
  have h₀ : ⟪T.inward x,M.A i (T.foot x)⟫ = 0 := by
    rw [T.inward_eq z.tube,inner_neg_left,M.tangent _ (T.foot_mem z.tube),neg_zero]
  rw [T.inward_norm z.tube,one_mul,inner_sub_right,h₀,sub_zero] at hv
  rw [T.inward_norm z.tube,one_mul] at hw
  rw [inner_add_right,real_inner_smul_right,mul_add,add_comm (R*δ)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hδ.1,mul_comm R δ]
  apply add_le_add
  · exact (hv.trans ht).trans (mul_le_mul_of_nonneg_right
      (by unfold R; linarith [abs_nonneg A,abs_nonneg B]) z.depth_pos.le)
  exact mul_le_mul_of_nonneg_left ((hw.trans (hb _ (subset_closure hx.1))).trans
    (by unfold R; linarith [abs_nonneg A,abs_nonneg C])) hδ.1.le

variable [Fintype ι]

theorem outer_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ B : ℝ}, δ ∈ Ioc 0 1 → ∀ {α : ι → Smooth ℝ} (t : ℝ),
    (∀ i, ‖(α i).val t‖ ≤ B) → OuterSize T δ (C*B) (M.outer T α δ t) := by
  choose C hc he using M.mode_size T
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hc i),?_⟩
  intro δ B hδ α t ha
  rw [Finset.sum_mul]
  let r := fun i : ι × Bool => Real.cos ((M.n i.1:ℝ)/δ^2*t + phaseOffset i.2) * (α i.1).val t
  have hr (i : ι × Bool) : ‖r i‖ ≤ B := by
    unfold r
    rw [norm_mul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (ha i.1)
  unfold outer
  simpa only [r,Pi.smul_apply,mul_smul] using OuterSize.sum
    (fun i => (he i hδ).smul (hr i))

theorem outer_cont (α : ι → Smooth ℝ) (δ : ℝ) (I : Set ℝ) :
    ContinuousOn (M.outer T α δ).uncurry (I ×ˢ D.carrier) := by
  unfold Function.uncurry outer
  apply continuousOn_finsetSum
  intro i _
  have hc : ContinuousOn (fun z : SpaceTime 3 => M.b T i z.2) (I ×ˢ D.carrier) :=
    (M.b_cont T i).comp continuous_snd.continuousOn fun z hz => subset_closure hz.2
  have hcos : Continuous (fun z : SpaceTime 3 =>
      Real.cos ((M.n i.1:ℝ)/δ^2*z.1 + phaseOffset i.2)) := by fun_prop
  exact hcos.continuousOn.smul (((α i.1).regular.continuous.comp continuous_fst
    ).continuousOn.smul (((M.smooth i).continuous.comp continuous_snd).continuousOn.add (hc.const_smul δ)))

end Exterior

end NavierStokes.Three
