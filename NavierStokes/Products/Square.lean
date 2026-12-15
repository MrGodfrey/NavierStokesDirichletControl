module

public import NavierStokes.Products.Six
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated squaring in the scalar H¹ graph
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

noncomputable section

namespace NavierStokes.Domain.Powers

open Products

variable {d : ℕ} {D : Domain d} {u v : D.ScalarH1} {n : ℕ} {A B : ℝ}

private theorem value_bound (ha : Base D u A) (hv : MemLp v.val.fst 6 D.bulk)
    (hb : lpNorm v.val.fst 6 D.bulk ≤ B) :
    ∃ z : D.Bulk ℝ, (⇑z =ᵐ[D.bulk] fun x => v.val.fst x * v.val.fst x) ∧ ‖z‖ ≤ A * B^2 := by
  let : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  have hc : MemLp (fun _ : Point d => (1:ℝ)) 6 D.bulk := memLp_const _
  obtain ⟨hz,hz'⟩ := triple_bound hv hv hc (hv.aestronglyMeasurable.mul
    hv.aestronglyMeasurable) (show (0:ℝ) ≤ 1 by norm_num) (ae_of_all _ fun x => by
      simp [norm_mul])
  refine ⟨_,hz.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp]
  refine hz'.trans ?_
  rw [one_mul,mul_comm A,sq]
  exact mul_le_mul (mul_self_le_mul_self lpNorm_nonneg hb) ha.const lpNorm_nonneg
    (mul_self_nonneg B)

private theorem grad_bound (ha : Base D u A) (hs : Step D u v n)
    (hv : MemLp v.val.fst 6 D.bulk) (hab : A ≤ B) (hb : lpNorm v.val.fst 6 D.bulk ≤ B)
    (i : Fin d) :
    ∃ g : D.Bulk ℝ, (⇑g =ᵐ[D.bulk] fun x => v.val.fst x * v.val.snd i x) ∧
      ‖g‖ ≤ 2*4^n*A*B^2 := by
  let : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  have hc : MemLp (fun _ : Point d => (1:ℝ)) 6 D.bulk := memLp_const _
  have hcv := hc.add hv.norm
  have hm := hv.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (v.val.snd i))
  obtain ⟨hg,hg'⟩ := triple_bound hv hcv (ha.mem i) hm
    (show (0:ℝ) ≤ 4^n by positivity) (by
      filter_upwards [hs.2 i] with x hx
      simp only [Pi.mul_apply,Pi.add_apply,norm_mul,Real.norm_of_nonneg
        (show 0 ≤ 1 + ‖v.val.fst x‖ by positivity)]
      refine (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq ?_
      ring)
  have hc' := lpNorm_add_le (g := fun x => ‖v.val.fst x‖) hc (by norm_num)
  rw [lpNorm_norm hv.aestronglyMeasurable] at hc'
  have hcv' := hc'.trans (add_le_add (ha.const.trans hab) hb)
  have ha' := lt_of_lt_of_le zero_lt_one ha.one
  have hb' := ha'.trans_le hab
  refine ⟨_,hg.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp]
  refine hg'.trans ?_
  calc
    _ ≤ (4:ℝ)^n * (B * (B+B) * A) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul hb hcv' lpNorm_nonneg hb'.le) (ha.bound i)
        lpNorm_nonneg (by positivity)
    _ = _ := by ring

theorem square [NeZero d] (ha : Base D u A) (hs : Step D u v n)
    (hv : MemLp v.val.fst 6 D.bulk) (hab : A ≤ B) (hb : lpNorm v.val.fst 6 D.bulk ≤ B) :
    ∃ z : D.ScalarH1, Step D u z (n+1) ∧ ‖z‖ ≤ Real.sqrt (1+d) * (4 * 4^n * A * B^2) := by
  obtain ⟨w,hw,hw'⟩ := value_bound ha hv hb
  choose g hg hg' using grad_bound ha hs hv hab hb
  let G : Fin d → D.Bulk ℝ := fun i => g i + g i
  have hG : D.HasGrad w (WithLp.toLp 2 G) := by
    intro i
    apply (High.deriv_ofL2_iff _ _ _).mp
    exact High.deriv_product (s := g i) v v i hw (hg i) (by
      filter_upwards [hg i] with x hx
      rw [hx,mul_comm])
  let z : D.ScalarH1 := ⟨WithLp.toLp 2 (w,WithLp.toLp 2 G),hG⟩
  have ha' := lt_of_lt_of_le zero_lt_one ha.one
  refine ⟨z,step_next hs hw ?_,scalar_norm_bound z (by positivity) ?_ ?_⟩
  · intro i
    change ⇑(g i + g i) =ᵐ[D.bulk] _
    filter_upwards [Lp.coeFn_add (g i) (g i),hg i] with x hx hi
    rw [hx,Pi.add_apply,hi,two_mul]
  · refine hw'.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact le_mul_of_one_le_left ha'.le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by norm_num)))
  · intro i
    exact (norm_add_le (g i) (g i)).trans ((add_le_add (hg' i) (hg' i)).trans_eq (by ring))

end NavierStokes.Domain.Powers
