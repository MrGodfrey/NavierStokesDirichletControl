module

public import NavierStokes.Linear.Response
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Invertibility of the drift correction on Stokes data

Solving for the total load is equivalent to the Volterra fixed-point
problem for the continuous velocity. In particular, the inverse acts on
all data and does not require a small interval.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Strong Stokes

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {a b : ℝ} (A : LinearFlow i a b)
    (B : C(Icc a b,V →L[ℝ] H))

theorem payload_eq (z y : Data V H a b) :
    payload A (path_continuous A.ordered B).continuousOn (Lp.memLp z.2) z.1 (A.state y) =
      z + response A B y := by
  rw [response_apply]
  refine Prod.ext (add_zero _).symm ?_
  have hm := rhs_mem (path_continuous A.ordered B).continuousOn (Lp.memLp z.2)
    (A.continuous y).continuousOn
  change hm.toLp _ = z.2 + drift A B y
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp,Lp.coeFn_add z.2 (drift A B y),drift_ae A B y] with t ht he hb
  rw [he,Pi.add_apply,hb]
  exact ht

private theorem invertible_of_unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (F : X →L[ℝ] X) (h : ∀ z, ∃! y, F y = z) :
    F.IsInvertible := by
  have hh := (Function.bijective_iff_existsUnique F).mpr h
  exact ⟨ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.mpr hh.1)
    (LinearMap.range_eq_top.mpr hh.2),rfl⟩

variable [CompleteSpace V] [CompleteSpace H]

theorem response_invertible (hc : IsCompactOperator i) (hi : Function.Injective i) :
    (ContinuousLinearMap.id ℝ (Data V H a b) - response A B).IsInvertible := by
  apply invertible_of_unique
  intro z
  let P := payload A (path_continuous A.ordered B).continuousOn (Lp.memLp z.2) z.1
  have he (y : Data V H a b) :
      (ContinuousLinearMap.id ℝ (Data V H a b) - response A B) y = z ↔ y = P (A.state y) := by
    change y - response A B y = z ↔ y = _
    rw [sub_eq_iff_eq_add,show P (A.state y) = _ from payload_eq A B z y]
  have hn (t) (_ : t ∈ Icc a b) : ‖path A.ordered B t‖ ≤ ‖B‖ := path_bound _ _ _
  obtain ⟨W,hW,huniq⟩ := (output_volterra A (path_continuous A.ordered B).continuousOn
    (Lp.memLp z.2) z.1 hc hi hn).existsUnique (norm_nonneg B)
  change A.state (P W) = W at hW
  refine ⟨P W,(he _).mpr (by rw [hW]),fun y hy => ?_⟩
  have hh := (he y).mp hy
  have hw : A.state y = W := huniq (A.state y) (congrArg A.state hh.symm)
  exact hh.trans (congrArg P hw)

theorem smooth_change {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (L : ℝ → X →L[ℝ] X) (G : X →L[ℝ] X) (hL : ContDiff ℝ ∞ L)
    (hi : (ContinuousLinearMap.id ℝ X - L 1).IsInvertible) (z : X) :
    ∃ φ : ℝ → X, ContDiffAt ℝ ∞ φ 1 ∧
      ∀ᶠ c in 𝓝 (1 : ℝ), φ c = z + c • L c (φ c) + (1-c) • G (φ c) := by
  let F := fun c : ℝ => ContinuousLinearMap.id ℝ X - (c • L c + (1-c) • G)
  have he : (F 1).IsInvertible := by simpa [F] using hi
  have hf : ContDiff ℝ ∞ F := contDiff_const.sub
    ((contDiff_id.smul hL).add ((contDiff_const.sub contDiff_id).smul contDiff_const))
  refine ⟨fun c => (F c).inverse z,
    (he.contDiffAt_map_inverse.comp 1 hf.contDiffAt).clm_apply contDiffAt_const,?_⟩
  filter_upwards [(hf.continuous.tendsto 1).eventually he.eventually_nhds] with c h
  have h' := h.self_apply_inverse z
  change (F c).inverse z - (c • L c ((F c).inverse z) + (1-c) • G ((F c).inverse z)) = z at h'
  exact (sub_eq_iff_eq_add.mp h').trans (add_assoc _ _ _).symm

end NavierStokes.Linear
