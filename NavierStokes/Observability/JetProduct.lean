module

public import NavierStokes.Observability.ClassicalJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Products with smooth coefficients in the finite Sobolev norm

Use the recursive first derivative formula to track a common bound
for every ordered derivative through the specified order.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {k n : ℕ} {C M : ℝ} {f g : Point d → ℝ}

theorem dirs_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List (Fin d)) :
    dirs (fun x => f x + g x) l = fun x => dirs f l x + dirs g l x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [dirs,ih,dir,fderiv_fun_add ((dirs_smooth hf l).differentiable (by simp) x)
      ((dirs_smooth hg l).differentiable (by simp) x),add_apply]

theorem dirs_neg (f : Point d → ℝ) (l : List (Fin d)) :
    dirs (fun x => -f x) l = fun x => -dirs f l x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [dirs,ih,dir,fderiv_fun_neg,neg_apply]

theorem L2Jet.neg (h : L2Jet D k C f) : L2Jet D k C (fun x => -f x) := by
  refine ⟨h.smooth.neg,fun l hl => ?_⟩
  simp only [dirs_neg,neg_sq]
  exact h.le l hl

theorem L2Jet.add (h : L2Jet D k C f) (h' : L2Jet D k M g) :
    L2Jet D k (2*(C+M)) (fun x => f x + g x) := by
  refine ⟨h.smooth.add h'.smooth,fun l hl => ?_⟩
  rw [dirs_add h.smooth h'.smooth]
  have hf := (dirs_smooth h.smooth l).continuous
  have hg := (dirs_smooth h'.smooth l).continuous
  have hi : Integrable (fun x => dirs f l x ^ 2) D.bulk := integrable_bulk D (hf.pow 2)
  have hj : Integrable (fun x => dirs g l x ^ 2) D.bulk := integrable_bulk D (hg.pow 2)
  have hk : Integrable (fun x => (dirs f l x + dirs g l x)^2) D.bulk :=
    integrable_bulk D ((hf.add hg).pow 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (h.le l hl) (h'.le l hl))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_add hi hj,← integral_const_mul]
  refine integral_mono hk ((hi.add hj).const_mul 2) ?_
  intro x
  dsimp only
  linarith only [sq_nonneg (dirs f l x - dirs g l x)]

theorem L2Jet.zero (D : Domain d) (k : ℕ) : L2Jet D k 0 (fun _ => 0) := by
  have h (l : List (Fin d)) : dirs (fun _ : Point d => (0 : ℝ)) l = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      funext x
      simp [dirs,ih,dir]
  refine ⟨contDiff_const,fun l _ => ?_⟩
  simp [h]

/-- A common coefficient bound on the domain. -/
structure CoeffJet (D : Domain d) (k : ℕ) (M : ℝ) (g : Point d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  le : ∀ l : List (Fin d), l.length ≤ k → ∀ x ∈ D.carrier, |dirs g l x| ≤ M

theorem CoeffJet.diff (h : CoeffJet D (k+1) M g) (i : Fin d) :
    CoeffJet D k M (dir i g) := by
  refine ⟨dir_smooth h.smooth i,fun l hl x hx => ?_⟩
  rw [← dirs_snoc]
  exact h.le _ (by simpa using Nat.succ_le_succ hl) _ hx

theorem CoeffJet.lower (h : CoeffJet D (k+1) M g) : CoeffJet D k M g :=
  ⟨h.smooth,fun l hl => h.le l (Nat.le_succ_of_le hl)⟩

private theorem base_product (h : L2Jet D k C f) (ha : CoeffJet D k M g) :
    (∫ x, (g x * f x)^2 ∂D.bulk) ≤ 4^k * M^2 * C := by
  have hi : Integrable (fun x => (f x)^2) D.bulk :=
    integrable_bulk D (h.smooth.continuous.pow 2)
  have hj : Integrable (fun x => (g x * f x)^2) D.bulk :=
    integrable_bulk D ((ha.smooth.continuous.mul h.smooth.continuous).pow 2)
  have hg : M^2 ≤ 4^k * M^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
  refine le_trans ?_ (mul_le_mul hg h.base (integral_nonneg fun _ => sq_nonneg _) (by positivity))
  rw [← integral_const_mul]
  refine integral_mono_ae hj (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  simp only [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha.le [] (Nat.zero_le _) x hx) 2

theorem L2Jet.multiply (h : L2Jet D k C f) (ha : CoeffJet D k M g) :
    L2Jet D k (4^k * M^2 * C) (fun x => g x * f x) := by
  induction k generalizing f g with
  | zero =>
    refine ⟨ha.smooth.mul h.smooth,fun l hl => ?_⟩
    have he : l = [] := by simpa using hl
    rw [he]
    exact base_product h ha
  | succ k ih =>
    refine succ (ha.smooth.mul h.smooth) (base_product h ha) (fun i => ?_)
    rw [show dir i (fun x => g x * f x) =
      fun x => g x * dir i f x + dir i g x * f x by
        funext x
        rw [dir_mul ha.smooth h.smooth,mul_comm (f x)]]
    have h₁ := ih (h.diff i) ha.lower
    have h₂ := ih (h.mono (Nat.le_succ k) le_rfl) (ha.diff i)
    exact (h₁.add h₂).mono le_rfl (by rw [pow_succ]; exact le_of_eq (by ring))

end NavierStokes.Observability.Heat
