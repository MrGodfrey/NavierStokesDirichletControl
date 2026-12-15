module

public import NavierStokes.Linear.Duality
import Mathlib.Tactic.Linarith

/-!
# The linear space of homogeneous trajectories and their observations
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
    {i : V →L[ℝ] H} {a b : ℝ} {x y : V} {f g d e : ℝ → H} {w u : ℝ → V}
    {B : ℝ → V →L[ℝ] H}

theorem Solution.zero (i : V →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (a b : ℝ) :
    Solution i B a b 0 0 0 0 := by
  refine ⟨rfl,continuousOn_const,MemLp.zero,fun t _ => ?_,?_⟩
  · simp
  · filter_upwards with t z
    simp [rhs]

theorem Solution.add (h : Solution i B a b x f w d) (k : Solution i B a b y g u e) :
    Solution i B a b (x+y) (f+g) (w+u) (d+e) := by
  refine ⟨by rw [Pi.add_apply,h.strong.initial,k.strong.initial],
    h.strong.continuous.add k.strong.continuous,h.strong.rate.add k.strong.rate,?_,?_⟩
  · intro t ht
    have hm := timeMeasure_Ioc_le (show a ≤ a from le_rfl) ht.2
    rw [Pi.add_apply,map_add,h.strong.primitive t ht,k.strong.primitive t ht,map_add,
      integral_add' ((h.strong.rate.mono_measure hm).integrable (by norm_num))
        ((k.strong.rate.mono_measure hm).integrable (by norm_num))]
    abel
  · filter_upwards [h.strong.equation,k.strong.equation] with t ht kt z
    have h₁ := ht z
    have h₂ := kt z
    simp only [rhs,Pi.add_apply,map_add,inner_add_right] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

theorem Solution.smul (h : Solution i B a b x f w d) (c : ℝ) :
    Solution i B a b (c • x) (c • f) (c • w) (c • d) := by
  refine ⟨by rw [Pi.smul_apply,h.strong.initial],
    continuousOn_const.smul h.strong.continuous,h.strong.rate.const_smul c,?_,?_⟩
  · intro t ht
    simp only [Pi.smul_apply,map_smul,h.strong.primitive t ht,smul_add,integral_smul]
  · filter_upwards [h.strong.equation] with t ht z
    simp only [rhs,Pi.smul_apply,map_smul,← smul_add,real_inner_smul_right,← mul_add]
    exact congrArg (c * ·) (ht z)

def trajectories (i : V →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (a b : ℝ) :
    Submodule ℝ ((ℝ → V) × (ℝ → H)) where
  carrier := {q | Solution i B a b (q.1 a) 0 q.1 q.2}
  zero_mem' := Solution.zero i B a b
  add_mem' := by
    intro p q hp hq
    have h := Solution.add (show Solution i B a b (p.1 a) 0 p.1 p.2 from hp)
      (show Solution i B a b (q.1 a) 0 q.1 q.2 from hq)
    rw [add_zero] at h
    exact h
  smul_mem' := by
    intro c p hp
    have h := Solution.smul (show Solution i B a b (p.1 a) 0 p.1 p.2 from hp) c
    rw [smul_zero] at h
    exact h

theorem trajectory_solution (q : trajectories i B a b) :
    Solution i B a b (q.val.1 a) 0 q.val.1 q.val.2 := q.property

def terminal (i : V →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (a b : ℝ) :
    trajectories i B a b →ₗ[ℝ] H where
  toFun q := i (q.val.1 b)
  map_add' _ _ := map_add i _ _
  map_smul' _ _ := map_smul i _ _

def reading (P : H →L[ℝ] U) (q : trajectories i B a b) : ℝ → U :=
  fun t => P (i (q.val.1 (reflect a b t)))

theorem reading_mem (P : H →L[ℝ] U) (q : trajectories i B a b) :
    MemLp (reading P q) 2 (timeMeasure a b) := by
  have hc := (P.continuous.comp i.continuous).comp_continuousOn
    (trajectory_solution q).strong.continuous
  have hm := Galerkin.continuous_memLp_two hc
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hm
  exact hm.comp_measurePreserving (reflect_time a b)

def observe (P : H →L[ℝ] U) : trajectories i B a b →ₗ[ℝ] Lp U 2 (timeMeasure a b) where
  toFun q := (reading_mem P q).toLp _
  map_add' q r := by
    apply Lp.ext
    filter_upwards [(reading_mem P (q+r)).coeFn_toLp,(reading_mem P q).coeFn_toLp,
      (reading_mem P r).coeFn_toLp,Lp.coeFn_add ((reading_mem P q).toLp _)
        ((reading_mem P r).toLp _)] with t ht hq hr he
    change ((reading_mem P (q+r)).toLp _) t =
      (((reading_mem P q).toLp _ + (reading_mem P r).toLp _) : Lp U 2 (timeMeasure a b)) t
    rw [ht,he,Pi.add_apply,hq,hr]
    simp [reading]
  map_smul' c q := by
    apply Lp.ext
    filter_upwards [(reading_mem P (c • q)).coeFn_toLp,(reading_mem P q).coeFn_toLp,
      Lp.coeFn_smul c ((reading_mem P q).toLp _)] with t ht hq he
    change ((reading_mem P (c • q)).toLp _) t =
      ((c • (reading_mem P q).toLp _) : Lp U 2 (timeMeasure a b)) t
    rw [ht,he,Pi.smul_apply,hq]
    simp [reading]

end NavierStokes.Linear
