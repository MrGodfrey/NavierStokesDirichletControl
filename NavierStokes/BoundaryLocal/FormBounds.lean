module

public import NavierStokes.BoundaryLocal.TimeStep
public import NavierStokes.Strong.Quadratic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous bounds in the form, time derivative, and elliptic norms -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Strong Stokes

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {a b M R S : ℝ} {x : V} {d f : ℝ → H}
    {w : ℝ → V} {B : ℝ → V →L[ℝ] H}

structure FormBounds (i : V →L[ℝ] H) (a b : ℝ) (w : ℝ → V) (d : ℝ → H)
    (R : ℝ) : Prop where
  form : ∀ t ∈ Icc a b, ‖w t‖ ≤ R
  rate : ∃ hd : MemLp d 2 (timeMeasure a b), ‖hd.toLp _‖ ≤ R
  elliptic : ∃ g : ℝ → H, ∃ hg : MemLp g 2 (timeMeasure a b), ‖hg.toLp _‖ ≤ R ∧
    ∀ᵐ t ∂timeMeasure a b, ∀ z, ⟪z,w t⟫ = ⟪i z,g t⟫

theorem FormBounds.mono (h : FormBounds i a b w d R) (he : R ≤ S) : FormBounds i a b w d S := by
  obtain ⟨hr,h₁⟩ := h.rate
  obtain ⟨g,hg,h₂,h₃⟩ := h.elliptic
  exact ⟨fun t ht => (h.form t ht).trans he,⟨hr,h₁.trans he⟩,g,hg,h₂.trans he,h₃⟩

def formCost (M : ℝ) : ℝ := 4 * Real.exp (2*M^2)

def strongCost (M : ℝ) : ℝ := formCost M + 3 + 2 * M * formCost M

theorem formCost_pos (M : ℝ) : 0 < formCost M := by unfold formCost;positivity

theorem strongCost_ge (hM : 0 ≤ M) : 1 ≤ strongCost M := by
  have := formCost_pos M
  unfold strongCost
  linarith [show 0 ≤ 2 * M * formCost M by positivity]

variable [CompleteSpace V] [CompleteSpace H]

theorem form_bounds (h : Solution i B a b x f w d)
    (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hab : a ≤ b) (hlen : b-a ≤ 1)
    (hB : BoundedDrift B a b M) (hx : ‖x‖ ≤ R)
    (hf : MemLp f 2 (timeMeasure a b)) (hn : ‖hf.toLp _‖ ≤ R) :
    FormBounds i a b w d (strongCost M * R) := by
  have hM := (norm_nonneg _).trans (hB.bound a (left_mem_Icc.mpr hab))
  have hR := (norm_nonneg _).trans hx
  have hp := formCost_pos M
  have hw (t) (ht : t ∈ Icc a b) : ‖w t‖ ≤ formCost M * R := by
    refine (h.form_bound hc hi hB.continuous hf hB.bound ht).trans ?_
    refine mul_le_mul ?_ (max_le hx hn) (le_max_of_le_left (norm_nonneg _)) hp.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (by positivity) hlen)) (by norm_num)
  have hg := rhs_mem hB.continuous hf h.strong.continuous
  have hr : ‖hg.toLp _‖ ≤ (1+M*formCost M)*R := by
    refine (time_norm_add hab hlen hg hf (show 0 ≤ M*(formCost M*R) by positivity)
      (fun t ht => (norm_add_le _ _).trans (add_le_add le_rfl (((B t).le_opNorm _).trans
        (mul_le_mul (hB.bound t ht) (hw t ht) (norm_nonneg _) hM))))).trans ?_
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add hn le_rfl
  have hd : ‖h.strong.rate.toLp _‖ ≤ (2+M*formCost M)*R := by
    refine (rate_norm_bound h.strong hc hi hab hg).trans ((add_le_add hx hr).trans ?_)
    exact le_of_eq (by ring)
  have hm := show 0 ≤ M*formCost M by positivity
  refine ⟨fun t ht => (hw t ht).trans (mul_le_mul_of_nonneg_right ?_ hR),
    ⟨h.strong.rate,hd.trans (mul_le_mul_of_nonneg_right ?_ hR)⟩,
    rhs B f w - d,hg.sub h.strong.rate,?_,?_⟩
  · unfold strongCost;linarith
  · unfold strongCost;linarith
  · rw [hg.toLp_sub h.strong.rate]
    refine (norm_sub_le _ _).trans ((add_le_add hr hd).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold strongCost;linarith) hR
  filter_upwards [h.strong.equation] with t ht z
  rw [Pi.sub_apply,inner_sub_right,← ht z,add_sub_cancel_right]

end NavierStokes.Linear.Boundary
