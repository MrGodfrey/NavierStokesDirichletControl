module

public import NavierStokes.Pressure.Support
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Same-order derivative estimates for the local inverse

The two maps in the kernel are translations of linear contractions. The
only derivative factors are the two input seminorms and the binomial
Leibniz factor. The support enlargement is independent of the order.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory Metric
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {A B : ℝ}

def JetsThrough (k : ℕ) (A : ℝ) (f : E → ℝ) : Prop :=
  ∀ j ≤ k, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A

theorem JetsThrough.comp {f : F → ℝ} (h : JetsThrough k A f)
    (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) : JetsThrough k A (f ∘ L) := by
  intro j hj z
  rw [L.iteratedFDeriv_comp_right hf z (by simp)]
  exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _)
      (by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL))).trans (h j hj _)

theorem JetsThrough.mul_bound {f g : E → ℝ} (hA : 0 ≤ A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : JetsThrough k A f) (h' : JetsThrough k B g) (z : E) :
    ‖iteratedFDeriv ℝ k (fun x => f x * g x) z‖ ≤ 2^k * A * B := by
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f z‖ * ‖iteratedFDeriv ℝ (k-j) g z‖ :=
      norm_iteratedFDeriv_mul_le hf hg z (by simp)
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * A * B := by
      gcongr with j hj
      · exact h j (Finset.mem_range_succ_iff.mp hj) _
      · exact h' _ (Nat.sub_le k j) _
    _ = _ := by simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl

variable {d : ℕ} {c : Point d} {r : ℝ} {f g : SpaceTime d → ℝ}

def timePart (d : ℕ) : SpaceTime d →L[ℝ] SpaceTime d :=
  (ContinuousLinearMap.fst ℝ ℝ (Point d)).prod 0

theorem JetsThrough.sample (hg : ContDiff ℝ ∞ g) (h : JetsThrough k B g)
    (y : Point d) : JetsThrough k B (fun z : SpaceTime d => g (z.1,y)) := by
  have hL : ‖timePart d‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖(z.1,(0 : Point d))‖ ≤ 1 * ‖z‖
    simp [Prod.norm_def]
  have eq : (fun z : SpaceTime d => g (z.1,y)) =
      (fun z : SpaceTime d => g (z + (0,y))) ∘ timePart d := by
    funext z
    change g (z.1,y) = g (z.1 + 0, 0 + y)
    rw [add_zero, zero_add]
  rw [eq]
  apply JetsThrough.comp _ (hg.comp (contDiff_id.add contDiff_const)) _ hL
  intro i hi z
  simp only [Function.comp_def, id_eq]
  rw [iteratedFDeriv_comp_add_right]
  exact h _ hi _

theorem JetsThrough.density_bound {ρ : Point d → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (h : JetsThrough k B ρ) : JetsThrough k B (density ρ) := by
  apply h.comp hρ (ContinuousLinearMap.snd ℝ ℝ (Point d))
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖z.2‖ ≤ 1 * ‖z‖
  simp [Prod.norm_def]

theorem kernel_bound (hA : 0 ≤ A) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : JetsThrough k A f) (h' : JetsThrough k B g)
    (i : Fin d) (z : SpaceTime d) (p : Param d) (hp : p ∈ params c r) :
    ‖iteratedFDeriv ℝ k (fun x => kernel c f g i x p) z‖ ≤ r * (2^k * A * B) := by
  have ht : ContDiff ℝ ∞ (fun x => term c f g x p) :=
    (term_smooth c hf hg).comp (contDiff_id.prodMk contDiff_const)
  change ‖iteratedFDeriv ℝ k ((p.1-c) i • (fun x => term c f g x p)) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (ht.of_le (by simp)).contDiffAt, norm_smul]
  have hv : ‖(p.1-c) i‖ ≤ r := (PiLp.norm_apply_le _ _).trans (mem_closedBall_iff_norm.mp hp.1)
  apply mul_le_mul hv _ (norm_nonneg _) ((norm_nonneg _).trans hv)
  apply JetsThrough.mul_bound hA (hf.comp (contDiff_id.sub contDiff_const))
    (hg.comp (contDiff_fst.prodMk contDiff_const)) _ (h'.sample hg p.1)
  intro j hj x
  simp only [Function.comp_def, id_eq]
  rw [iteratedFDeriv_comp_sub]
  exact h j hj _

theorem segment_bound (hA : 0 ≤ A) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : JetsThrough k A f) (h' : JetsThrough k B g)
    (i : Fin d) (z : SpaceTime d) :
    ‖iteratedFDeriv ℝ k (segment c r f g i) z‖ ≤
      r * (2^k * A * B) * volume.real (params c r) :=
  param_bound (compact_params c r) (kernel_smooth c hf hg i) k z
    (kernel_bound hA hf hg h h' i z)

theorem solve_bound {ρ : Point d → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (h : JetsThrough k A f) (h' : JetsThrough k B ρ)
    (i : Fin d) (z : SpaceTime d) :
    ‖iteratedFDeriv ℝ k (solve c r ρ f i) z‖ ≤
      (2 * r * 2^k * B * volume.real (params c r)) * A := by
  have hd := density_smooth hρ
  have hb := h'.density_bound hρ
  unfold solve
  rw [iteratedFDeriv_sub_apply ((segment_smooth c r hf hd i).of_le (by simp)).contDiffAt
    ((segment_smooth c r hd hf i).of_le (by simp)).contDiffAt]
  refine (norm_sub_le _ _).trans ((add_le_add (segment_bound hA hf hd h hb i z)
    (segment_bound hB hd hf hb h i z)).trans ?_)
  exact le_of_eq (by ring)

end
end NavierStokes.Pressure
