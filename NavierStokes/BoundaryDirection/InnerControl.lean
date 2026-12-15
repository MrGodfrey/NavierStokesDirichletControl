module

public import NavierStokes.BoundaryDirection.InnerRegular
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B M δ c H L : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d} {F G : SpaceTime d → Point d} {f : Profile}


structure InnerControl (D : Domain d) (δ c H : ℝ) (F : SpaceTime d → Point d) : Prop where
  smooth : ContDiff ℝ ∞ F
  value : ∀ t, ∀ x ∈ D.carrier, ‖F (t,x)‖ ≤ H*envelope D c δ x
  grad : ∀ t, ∀ x ∈ D.carrier, ‖fderiv ℝ (sectionAt F t) x‖ ≤ H*δ⁻¹*envelope D c δ x
  space : ∀ t, ∀ x ∈ D.carrier, JetBound 2 (sectionAt F t) x (H*δ⁻¹^2)
  time : ∀ t, ∀ x ∈ D.carrier, ‖deriv (fun r => F (r,x)) t‖ ≤ H*δ⁻¹^2

namespace InnerControl

theorem temporal (h : InnerControl D δ c H F) (t : ℝ) (x : Point d) :
    DifferentiableAt ℝ (fun r => F (r,x)) t :=
  (h.smooth.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) _

theorem zero : InnerControl D δ c 0 0 := by
  refine ⟨contDiff_const,?_,?_,?_,?_⟩
  · simp
  · intro t x _
    change ‖fderiv ℝ (fun _ => (0:Point d)) x‖ ≤ _
    simp
  · intro t x _
    rw [zero_mul]
    exact jet_zero 2 x
  · simp

theorem mono (h : InnerControl D δ c H F) (hδ : 0 < δ) (hl : H ≤ L) :
    InnerControl D δ c L F := by
  refine ⟨h.smooth,fun t x hx => (h.value t x hx).trans ?_,fun t x hx =>
    (h.grad t x hx).trans ?_,fun t x hx => (h.space t x hx).mono ?_,fun t x hx =>
    (h.time t x hx).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (inv_nonneg.mpr hδ.le)) (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

theorem add (h : InnerControl D δ c H F) (g : InnerControl D δ c L G) :
    InnerControl D δ c (H+L) (F+G) := by
  refine ⟨h.smooth.add g.smooth,?_,?_,?_,?_⟩
  · intro t x hx
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.value t x hx) (g.value t x hx))
  · intro t x hx
    change ‖fderiv ℝ (sectionAt F t + sectionAt G t) x‖ ≤ _
    rw [fderiv_add ((section_smooth h.smooth t).differentiable (by simp) x)
      ((section_smooth g.smooth t).differentiable (by simp) x),add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.grad t x hx) (g.grad t x hx))
  · intro t x hx
    rw [add_mul]
    exact (h.space t x hx).add (g.space t x hx) (section_smooth h.smooth t).contDiffAt
      (section_smooth g.smooth t).contDiffAt
  · intro t x hx
    change ‖deriv ((fun r => F (r,x)) + (fun r => G (r,x))) t‖ ≤ _
    rw [deriv_add (h.temporal t x) (g.temporal t x),add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.time t x hx) (g.time t x hx))

theorem scale (h : InnerControl D δ c H F) {a : ℝ} (ha : 0 ≤ a) :
    InnerControl D δ c (a*H) (a • F) := by
  refine ⟨h.smooth.const_smul a,?_,?_,?_,?_⟩
  · intro t x hx
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.value t x hx) ha
  · intro t x hx
    change ‖fderiv ℝ (a • sectionAt F t) x‖ ≤ _
    rw [fderiv_const_smul ((section_smooth h.smooth t).differentiable (by simp) x),
      norm_smul,Real.norm_of_nonneg ha,mul_assoc a,mul_assoc a]
    exact mul_le_mul_of_nonneg_left (h.grad t x hx) ha
  · intro t x hx j hj
    change ‖iteratedFDeriv ℝ j (a • sectionAt F t) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((section_smooth h.smooth t).contDiffAt.of_le (by simp)),
      norm_smul,Real.norm_of_nonneg ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.space t x hx j hj) ha
  · intro t x hx
    change ‖deriv (a • (fun r => F (r,x))) t‖ ≤ _
    rw [((h.temporal t x).hasDerivAt.const_smul a).deriv,norm_smul,Real.norm_of_nonneg ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.time t x hx) ha

theorem sum {Y : ι → SpaceTime d → Point d} (h : ∀ i, InnerControl D δ c H (Y i)) :
    InnerControl D δ c (Fintype.card ι * H) (∑ i, Y i) := by
  classical
  rw [← show ∑ _i : ι, H = Fintype.card ι * H by simp]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

end InnerControl

end NavierStokes.BoundaryDirection
