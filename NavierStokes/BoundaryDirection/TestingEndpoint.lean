module

public import NavierStokes.BoundaryDirection.TestingError
public import NavierStokes.BoundaryDirection.TestingTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Terminal H¹ estimate for the normal-boundary correction -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Smoothing Real

variable {d : ℕ} {D : Domain d} {G : Background d} {a b p q s t h δ B M σ : ℝ}
  {R : ℝ → ℝ → Point d → Point d} {k : ℕ}


open Linear.Boundary Remainder Strong

variable {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

private theorem last_scale {x y E : ℝ} (hh : h ∈ Ioc 0 1) (hy : 0 ≤ y) (he : 0 ≤ E)
    (hxy : h/16*x^2 ≤ E*y^2) : x ≤ (1+4*Real.sqrt E)*h⁻¹*y := by
  have ht := hh.1
  rw [mul_assoc,mul_left_comm,← div_eq_inv_mul,le_div_iff₀ ht]
  apply le_of_sq_le_sq _ (by positivity)
  refine le_trans (b := (4*Real.sqrt E*y)^2) ?_ ?_
  · rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt he]
    linarith only [hxy,mul_le_mul_of_nonneg_left
      (pow_le_of_le_one ht.le hh.2 (show 2 ≠ 0 by decide)) (sq_nonneg x)]
  · gcongr; linarith

theorem test_tail (hd : d = 2 ∨ d = 3) (G : Background d)
    (hn : Relative D.massInclusion N) (hr : Realizes D hd N) (p q : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a h : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    ∀ {x : D.VGraph} {v : ℝ → D.VGraph} {e l : D.Path},
    Evolution D.massInclusion N (G.forward D) (a+29*h/32) (a+h) x 0 v e l →
    (∀ t ∈ Icc (a+29*h/32) (a+h), ‖v t‖ ≤ 1) →
    ‖v (a+h)‖ ≤ C*h⁻¹*‖D.massInclusion (v (a+15*h/16))‖ := by
  obtain ⟨M,hM,hj⟩ := JetBound.compact (G.forward_smooth D) (isCompact_Icc (a := p) (b := q)) 0
  obtain ⟨K,hK,hk⟩ := hn (1/2) (by norm_num)
  let E := Real.exp ((2*(M+K))^2) * Real.exp (M^2)
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨1+4*Real.sqrt E,le_add_of_nonneg_right (by positivity),?_⟩
  intro a h ha hb hh x v e l hv hm
  let s := a+15*h/16
  have ht := hh.1
  have hs : a+29*h/32 ≤ s := by unfold s; linarith
  have hl : s ≤ a+h := by unfold s; linarith
  have hu := hv.restrict hs hl le_rfl
  have hL : ∀ r ∈ Icc s (a+h), ‖G.forward D r‖ ≤ M :=
    fun r h => (hj r (Icc_subset_Icc (by unfold s; linarith) hb h)).base
  have hz : ∀ᵐ r ∂timeMeasure s (a+h), ⟪D.massInclusion (v r),N (v r) (l r)⟫ = 0 := by
    filter_upwards [hu.adjoint] with r he
    unfold Domain.massInclusion at he ⊢
    rw [hr,he]
    linarith only [D.trilinear_skew hd (v r) (v r) (v r)]
  have hN : ∀ᵐ r ∂timeMeasure s (a+h),
      ‖N (v r) (l r)‖ ≤ (1/2)*‖l r‖ + K*‖v r‖ := by
    filter_upwards [hu.adjoint,ae_restrict_mem measurableSet_Ioo] with r he hr'
    refine (hk (v r) (l r)).trans ?_
    rw [he]
    exact mul_le_of_le_one_left (by positivity) (hm r
      (Icc_subset_Icc hs le_rfl (Ioo_subset_Icc_self hr')))
  have H := tail_smoothing D.massInclusion_compact D.massInclusion_injective hu hl
    (by unfold s; linarith [hh.2]) hL hz hN
  rw [show a+h-s = h/16 by unfold s; ring,← mul_assoc] at H
  exact last_scale hh (norm_nonneg _) hE H

theorem test_endpoint (hd : d = 2 ∨ d = 3) (G : Background d)
    (hn : Relative D.massInclusion N) (hr : Realizes D hd N) (p q : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ m : ℕ, ∀ {a h σ δ B A T : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    0 < σ → 0 < δ → 0 ≤ B →
    ∀ {R} (r : LinearOscillation D a h σ k B R)
      {w : ℝ → D.VGraph} {f e : D.Path} {g : ℝ → ℝ}
      {x : D.VGraph} {v : ℝ → D.VGraph} {u l : D.Path},
    Linear.Solution D.massInclusion (G.forward D) a (a+h) 0 f w e →
    TimeBound a (a+h) g A →
    (∀ᵐ t ∂timeMeasure a (a+h), ∀ z : D.VGraph,
      |⟪f t + r.path t (t/δ^2),D.massInclusion z⟫| ≤ g t * ‖z‖) →
    Evolution D.massInclusion N (G.forward D) (a+29*h/32) (a+h) x 0 v u l →
    (∀ t ∈ Icc (a+29*h/32) (a+h), ‖v t‖ ≤ 1) →
    ‖D.massInclusion (v (a+15*h/16)) - D.massInclusion (w (a+15*h/16))‖ ≤ T →
    ‖v (a+h)‖ ≤ C*h⁻¹^m*(T+B*δ^(2*k)+A) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C,hC,m,hc⟩ := test_correction D G p q k
  obtain ⟨P,hP,hp⟩ := test_tail hd G hn hr p q
  refine ⟨P*C,one_le_mul_of_one_le_of_one_le hP hC,m+1,?_⟩
  intro a h σ δ B A T ha hb hh hσ hδ hB R r w f e g x v u l hw hg he hv hm ht
  have H := hh.1
  have hT := (norm_nonneg _).trans ht
  have hP' := zero_lt_one.trans_le hP
  have hh' : 1 ≤ C*h⁻¹^m := one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ ((one_le_inv₀ H).mpr hh.2))
  have hw' := hc ha hb hh hσ hδ hB r hw hg he
  have hu := (norm_le_norm_sub_add _ (D.massInclusion (w (a+15*h/16)))).trans
    (add_le_add (ht.trans (le_mul_of_one_le_left hT hh')) hw')
  refine (hp ha hb hh hv hm).trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
  rw [pow_succ]
  ring

end NavierStokes.BoundaryDirection
