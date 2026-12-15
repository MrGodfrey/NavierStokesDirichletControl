module

public import NavierStokes.Linear.WeightedGoal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform operator bounds on translated and reversed subintervals

The coefficient is evaluated at a translated reflected time. The
reflection costs no factor of the inverse interval length, even for
the time derivative of the drift.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Background

open Domain Domain.High Strong

variable {d : ℕ} (D : Domain d) (B : Background d) {a l t p q : ℝ}

theorem slab_time (ha : p ≤ a) (hb : a+l ≤ q) (ht : t ∈ Ioo 0 l) :
    reflect 0 l t+a ∈ Icc p q := by
  unfold reflect
  constructor <;> linarith [ht.1,ht.2]

theorem slab_backward (a l : ℝ) :
    (B.onSlab a l).backward D = fun t => B.backward D (reflect 0 l t+a) := rfl

private theorem deriv_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (a l t : ℝ) :
    ‖deriv (fun t => f (reflect 0 l t + a)) t‖ = ‖deriv f (reflect 0 l t+a)‖ := by
  have hg : HasDerivAt (fun t => reflect 0 l t+a) (-1) t :=
    ((hasDerivAt_id' t).const_sub (0+l)).add_const a
  have h := ((hf.differentiable (by simp) _).hasDerivAt.scomp t hg)
  change ‖deriv (f ∘ (fun t => reflect 0 l t + a)) t‖ = _
  rw [h.deriv,neg_one_smul,norm_neg]

private theorem norm_bound {E : Type*} [NormedAddCommGroup E] (f : ℝ → E)
    (h : Continuous f) (p q : ℝ) : ∃ K : ℝ, ∀ t ∈ Icc p q, ‖f t‖ ≤ K :=
  isCompact_Icc.exists_bound_of_continuousOn h.continuousOn

theorem slab_bounds (p q : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ a l, p ≤ a → a+l ≤ q → ∀ t ∈ Ioo 0 l,
      ‖(B.onSlab a l).backward D t‖ ≤ M ∧
      ‖deriv ((B.onSlab a l).backward D) t‖ ≤ M := by
  have h := B.backward_smooth D
  have hg := h.continuous_deriv (by simp)
  obtain ⟨K,hK⟩ := norm_bound (B.backward D) h.continuous p q
  obtain ⟨L,hL⟩ := norm_bound (deriv (B.backward D)) hg p q
  refine ⟨max 1 (max K L),le_max_left ..,fun a l ha hb t ht => ?_⟩
  have hs := slab_time ha hb ht
  rw [B.slab_backward,deriv_norm h]
  exact ⟨(hK _ hs).trans ((le_max_left ..).trans (le_max_right ..)),
    (hL _ hs).trans ((le_max_right ..).trans (le_max_right ..))⟩

theorem sym_bound (hd : d = 2 ∨ d = 3) (p q : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc p q, ∀ (v : D.VGraph) (U : D.vectorSobolev (k+2)),
      D.vectorSobolevEmbed (k+2) U = D.massInclusion v →
      ∃ Y : D.vectorSobolev (k+1), D.vectorSobolevEmbed (k+1) Y = B.sym D t v ∧
        ‖Y‖ ≤ C*‖U‖ := by
  choose F hF using D.exists_highFlux hd k
  let T := fun (t : ℝ) (j r : Fin d) => F j (bodySobolev D B.smooth (k+2) t) ∘L
    D.vectorSobolevPartial (k+1) r
  have hc : Continuous T := by
    refine continuous_pi fun j => continuous_pi fun r => ?_
    exact ((F j).continuous.comp (bodySobolev_smooth D B.smooth (k+2)).continuous).clm_comp
      continuous_const
  obtain ⟨M,hM⟩ := norm_bound T hc p q
  refine ⟨∑ _j : Fin d, (|M|+|M|),by positivity,fun t ht v U hU => ?_⟩
  let Y : D.vectorSobolev (k+1) := fun i => ∑ j, ((T t j j U) i + (T t j i U) j)
  refine ⟨Y,D.velocity_ext (fun i => ?_),?_⟩
  · rw [D.component_vectorSobolevEmbed,B.sym_component]
    unfold Y
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add]
    exact congrArg₂ (· + ·) (product_component D B (hF j) t _ U hU i j)
      (product_component D B (hF j) t _ U hU j i)
  have hb (j r i) : ‖T t j r U i‖ ≤ |M| *‖U‖ := by
    have h₀ : ‖T t j r‖ ≤ |M| := (norm_le_pi_norm (T t j) r).trans
      ((norm_le_pi_norm (T t) j).trans ((hM t ht).trans (le_abs_self _)))
    exact (norm_le_pi_norm (T t j r U) i).trans (((T t j r).le_opNorm U).trans
      (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb j j i) (hb j i j))

end NavierStokes.Linear.Background
