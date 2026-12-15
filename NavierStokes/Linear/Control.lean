module

public import NavierStokes.Linear.Trajectories
public import NavierStokes.Linear.Extension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Observability gives a control with the same cost

It suffices to observe the reversed homogeneous evolution for form-domain
initial data. To certify the zero final state, take the final state itself
as the initial datum of this evolution.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Linear

open Stokes Energy

variable {V H U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {i : V →L[ℝ] H} {a b K : ℝ} {x y : V} {f d e : ℝ → H} {w u : ℝ → V}
    {B C : ℝ → V →L[ℝ] H} {P : H →L[ℝ] U}

def Observable (i : V →L[ℝ] H) (C : ℝ → V →L[ℝ] H) (P : H →L[ℝ] U)
    (a b K : ℝ) : Prop :=
  ∀ y u e, Solution i C a b y 0 u e →
    ‖i (u b)‖^2 ≤ K^2 * ∫ t in Ioc a b, ‖P (i (u t))‖^2

theorem observe_norm (P : H →L[ℝ] U) (hab : a ≤ b) (q : trajectories i C a b) :
    ‖observe P q‖ ^ 2 = ∫ t in Ioc a b, ‖P (i (q.val.1 t))‖ ^ 2 := by
  change ‖(reading_mem P q).toLp _‖ ^ 2 = _
  rw [norm_sq_interval (reading_mem P q) hab]
  change (∫ t in a..b, (fun r => ‖P (i (q.val.1 r))‖^2) (a+b-t)) = _
  rw [intervalIntegral.integral_comp_sub_left (fun r => ‖P (i (q.val.1 r))‖^2) (a+b),add_sub_cancel_right,add_sub_cancel_left,
    intervalIntegral.integral_of_le hab]

theorem Observable.bound (h : Observable i C P a b K) (hab : a ≤ b) (hK : 0 ≤ K)
    (q : trajectories i C a b) :
    ‖terminal i C a b q‖ ≤ K * ‖observe P q‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,observe_norm P hab]
  exact h _ _ _ (trajectory_solution q)

variable [CompleteSpace U] [CompleteSpace H]

theorem control_inner (P : H →L[ℝ] U) (F : Lp U 2 (timeMeasure a b))
    (q : trajectories i C a b) :
    (∫ t, ⟪ContinuousLinearMap.adjoint P (F t),i (q.val.1 (reflect a b t))⟫
      ∂timeMeasure a b) = ⟪F,observe P q⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(reading_mem P q).coeFn_toLp] with t ht
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun z => ⟪F t,z⟫) ht.symm

theorem Observable.control (h : Observable i C P a b K)
    (hab : a ≤ b) (hK : 0 ≤ K) (x : V) :
    ∃ F : Lp U 2 (timeMeasure a b), ‖F‖ ≤ K * ‖i x‖ ∧
      ∀ y u e, Solution i C a b y 0 u e →
        (∫ t, ⟪ContinuousLinearMap.adjoint P (F t),i (u (reflect a b t))⟫
          ∂timeMeasure a b) = -⟪i x,i (u b)⟫ := by
  obtain ⟨F,hF,hf⟩ := observe_control (observe P) (terminal i C a b)
    hK (h.bound hab hK) (i x)
  refine ⟨F,hF,fun y u e hu => ?_⟩
  let q : trajectories i C a b :=
    ⟨(u,e),show Solution i C a b (u a) 0 u e by rw [hu.strong.initial]; exact hu⟩
  exact (control_inner P F q).trans (hf q)

variable [CompleteSpace V]

theorem null_control (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hab : a ≤ b) (hB : ContinuousOn B (Icc a b)) (hC : ContinuousOn C (Icc a b))
    (hdual : Dual i a b B C) (hobs : Observable i C P a b K)
    (hK : 0 ≤ K) (x : V) :
    ∃ F : Lp U 2 (timeMeasure a b), ‖F‖ ≤ K * ‖i x‖ ∧
      ∃ w d, Solution i B a b x (fun t => ContinuousLinearMap.adjoint P (F t)) w d ∧
        w b = 0 := by
  obtain ⟨F,hF,he⟩ := hobs.control hab hK x
  have hf := (Lp.memLp F).continuousLinearMap_comp (ContinuousLinearMap.adjoint P)
  obtain ⟨w,d,hw⟩ := solve hc hi hB hf hab x
  obtain ⟨u,e,hu⟩ := solve hc hi hC (MemLp.zero (ε := H)) hab (w b)
  refine ⟨F,hF,w,d,hw,?_⟩
  have hp := hdual.pairing hab hw hu
  rw [he _ _ _ hu,add_neg_cancel,real_inner_self_eq_norm_sq] at hp
  apply hi
  rw [map_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)

end NavierStokes.Linear
