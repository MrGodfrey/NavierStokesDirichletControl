module

public import NavierStokes.Linear.Volterra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Drift as a Volterra operator on the form space
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Linear

open Strong Stokes

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {a b M : ℝ} {x : V} {f d : ℝ → H} {w : ℝ → V}
    {B : ℝ → V →L[ℝ] H}

def rhs (B : ℝ → V →L[ℝ] H) (f : ℝ → H) (w : ℝ → V) : ℝ → H :=
  fun t => f t + B t (w t)

def Solution (i : V →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (a b : ℝ)
    (x : V) (f : ℝ → H) (w : ℝ → V) (d : ℝ → H) : Prop :=
  StrongSolution i a b x (rhs B f w) w d

theorem rhs_mem (hB : ContinuousOn B (Icc a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hw : ContinuousOn w (Icc a b)) : MemLp (rhs B f w) 2 (timeMeasure a b) := by
  have h := Energy.Galerkin.continuous_memLp_two (hB.clm_apply hw)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at h
  exact hf.add h

theorem Solution.sub {y : V} {g e : ℝ → H} {u : ℝ → V}
    (h : Solution i B a b x f w d) (k : Solution i B a b y g u e) :
    Solution i B a b (x-y) (f-g) (w-u) (d-e) := by
  have he : rhs B (f-g) (w-u) = rhs B f w - rhs B g u := by
    funext t
    simp only [rhs,Pi.sub_apply,map_sub]
    abel
  unfold Solution
  rw [he]
  exact StrongSolution.sub h k

variable (A : LinearFlow i a b) (hB : ContinuousOn B (Icc a b))
    (hf : MemLp f 2 (timeMeasure a b)) (x : V) (W : C(Icc a b,V))

def payload : Data V H a b :=
  (x,(rhs_mem hB hf (path_continuous A.ordered W).continuousOn).toLp _)

def output : C(Icc a b,V) := A.state (payload A hB hf x W)

theorem output_spec :
    StrongSolution i a b x (rhs B f (path A.ordered W))
      (path A.ordered (output A hB hf x W)) (A.rate (payload A hB hf x W)) :=
  change_representatives A.ordered (A.solution (payload A hB hf x W)) (fun _ _ => rfl)
    (rhs_mem hB hf (path_continuous A.ordered W).continuousOn).coeFn_toLp
    (EventuallyEq.refl _ _)

theorem output_zero : ‖output A hB hf x 0‖ ≤ 2 * max ‖x‖ ‖hf.toLp _‖ := by
  have h0 : (payload A hB hf x 0).2 = hf.toLp _ := by
    apply Lp.ext
    filter_upwards [(rhs_mem hB hf (path_continuous A.ordered
      (0 : C(Icc a b,V))).continuousOn).coeFn_toLp,hf.coeFn_toLp] with r hr hr'
    change ((rhs_mem hB hf (path_continuous A.ordered
      (0 : C(Icc a b,V))).continuousOn).toLp _) r = _
    rw [hr,hr',rhs,show path A.ordered (0 : C(Icc a b,V)) r = 0 by rfl,map_zero,add_zero]
  refine (A.state.le_opNorm _).trans ?_
  rw [Prod.norm_def,h0]
  exact mul_le_mul_of_nonneg_right A.state_le (by positivity)

variable [CompleteSpace V] [CompleteSpace H]

theorem output_volterra (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hb : ∀ t ∈ Icc a b, ‖B t‖ ≤ M) : Volterra H M (output A hB hf x) := by
  intro U W
  let u := path A.ordered U
  let w := path A.ordered W
  have hu : Continuous u := path_continuous _ _
  have hw : Continuous w := path_continuous _ _
  have hm := (rhs_mem hB hf hu.continuousOn).sub (rhs_mem hB hf hw.continuousOn)
  refine ⟨_,hm,?_,?_⟩
  · intro r hr
    rw [Pi.sub_apply,rhs,rhs,add_sub_add_left_eq_sub,← map_sub]
    refine ((B r).le_opNorm _).trans ?_
    rw [dist_eq_norm,show u r = U ⟨r,hr⟩ from path_apply _ _ hr,
      show w r = W ⟨r,hr⟩ from path_apply _ _ hr]
    exact mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg _)
  · intro t
    have h := (output_spec A hB hf x U).sub (output_spec A hB hf x W)
    have he := h.form_interval hc hi hm t.property
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,Pi.sub_apply,
      path_apply _ _ t.property,path_apply _ _ t.property] at he
    exact he

end NavierStokes.Linear
