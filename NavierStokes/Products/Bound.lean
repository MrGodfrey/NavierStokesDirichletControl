module

public import NavierStokes.Products.Square
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded representatives of H² scalars in dimensions two and three

We use only the proved L⁶ inequality for H¹ graphs. A uniform bound
on the dyadic roots of the moments is enough, since the superlevel
set above that bound has vanishing L⁶ indicator norm.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

namespace Powers

private theorem growth {A B C : ℝ} {n : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B)
    (hC : 0 ≤ C) :
    A ≤ (1+C) * 4^n * B^2 := by
  have hB := hA.trans hAB
  have hp : 1 ≤ (1+C) * 4^n :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC) (one_le_pow₀ (by norm_num))
  exact hAB.trans ((le_self_pow₀ hB (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_left (sq_nonneg _) hp))

private theorem iter (hd : d = 2 ∨ d = 3) (u : D.ScalarH1) (hu : D.HasTwoGrad u) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ∃ v : D.ScalarH1,
      (⇑v.val.fst =ᵐ[D.bulk] fun x => u.val.fst x ^ (2^n : ℕ)) ∧
      MemLp v.val.fst 6 D.bulk ∧ lpNorm v.val.fst 6 D.bulk ≤ R^(2^n : ℕ) := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  obtain ⟨A,ha⟩ := base_exists hd u hu
  obtain ⟨C,hC,h⟩ := D.scalar_six hd
  have hA := zero_lt_one.trans_le ha.one
  let L : ℝ := 4*C*Real.sqrt (1+d)*A
  have hL : 0 ≤ L := by unfold L; positivity
  let K := 1+L
  have hK : 1 ≤ K := le_add_of_nonneg_right hL
  have hK' := zero_lt_one.trans_le hK
  let M (v : D.ScalarH1) := max A (lpNorm v.val.fst 6 D.bulk)
  have hM (v) : A ≤ M v := le_max_left _ _
  have hM' (v) : lpNorm v.val.fst 6 D.bulk ≤ M v := le_max_right _ _
  have hm (v) := hA.trans_le (hM v)
  let R := 4*K*M u
  have hi (n : ℕ) : ∃ v : D.ScalarH1, Step D u v n ∧
      4*K*4^n*M v ≤ R^(2^n : ℕ) := by
    induction n with
    | zero => exact ⟨u,step_zero u,by simp [R]⟩
    | succ n ih =>
      obtain ⟨v,hv,hw⟩ := ih
      obtain ⟨z,hz,hz'⟩ := square ha hv (h v).1 (hM v) (hM' v)
      have he : M z ≤ K*4^n*(M v)^2 := by
        apply max_le (growth ha.one (hM v) hL)
        refine (h z).2.trans ((mul_le_mul_of_nonneg_left hz' hC).trans ?_)
        calc
          _ = L*4^n*(M v)^2 := by unfold L; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left zero_le_one) (by positivity)) (sq_nonneg _)
      refine ⟨z,hz,?_⟩
      rw [pow_succ 2,pow_mul]
      refine (mul_le_mul_of_nonneg_left he (show 0 ≤ 4*K*4^(n+1) by positivity)).trans ?_
      rw [pow_succ]
      exact le_trans (le_of_eq (show 4*K*(4^n*4)*(K*4^n*M v^2) = (4*K*4^n*M v)^2
        by ring)) (pow_le_pow_left₀ (mul_nonneg (by positivity) (hm v).le) hw 2)
  refine ⟨R,mul_nonneg (by positivity) (hm u).le,fun n => ?_⟩
  obtain ⟨v,hv,hw⟩ := hi n
  have hp : (1:ℝ) ≤ 4*K*4^n := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hK) (one_le_pow₀ (by norm_num))
  exact ⟨v,hv.1,(h v).1,(hM' v).trans ((le_mul_of_one_le_left (hm v).le hp).trans hw)⟩

private theorem superlevel {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {R : ℝ} (hR : 0 ≤ R)
    (hi : ∀ n : ℕ, ∃ v : α → ℝ, (v =ᵐ[μ] fun x => f x ^ (2^n : ℕ)) ∧
      MemLp v 6 μ ∧ lpNorm v 6 μ ≤ R^(2^n : ℕ)) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ R+1 := by
  let S := {x | R+1 ≤ ‖f x‖}
  let g := S.indicator (fun _ => (1:ℝ))
  have hs : MeasurableSet S := measurableSet_le measurable_const hf.norm
  have hg : MemLp g 6 μ := MemLp.indicator hs.nullMeasurableSet (memLp_const _)
  have hp : 0 < R+1 := by positivity
  have ht : Tendsto (fun n : ℕ => (R/(R+1))^(2^n : ℕ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR hp.le)
      ((div_lt_one hp).mpr (lt_add_one _))).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have hz : lpNorm g 6 μ = 0 := by
    apply le_antisymm _ lpNorm_nonneg
    apply ge_of_tendsto ht
    filter_upwards with n
    obtain ⟨v,hv,hm,hb⟩ := hi n
    have he : ∀ᵐ x ∂μ, ‖((R+1)^(2^n : ℕ) • g) x‖ ≤ ‖v x‖ := by
      filter_upwards [hv] with x hx
      rw [hx,Pi.smul_apply,smul_eq_mul,norm_pow]
      by_cases hx' : x ∈ S
      · rw [show g x = 1 from indicator_of_mem hx' _,mul_one,Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ hp.le hx' _
      · rw [show g x = 0 from indicator_of_notMem hx' _,mul_zero,norm_zero]
        positivity
    have he' : lpNorm ((R+1)^(2^n : ℕ) • g) 6 μ ≤ lpNorm v 6 μ :=
      ENNReal.toReal_mono hm.eLpNorm_ne_top
        (eLpNorm_mono_ae (hg.const_smul _).aestronglyMeasurable he)
    rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg (by positivity),mul_comm] at he'
    rw [div_pow]
    exact (le_div_iff₀ (by positivity)).mpr (he'.trans hb)
  have he := (lpNorm_eq_zero hg (by norm_num)).mp hz
  filter_upwards [he] with x hx
  by_contra! h
  have hh : g x = 1 := indicator_of_mem (show x ∈ S from h.le) _
  exact one_ne_zero (hh.symm.trans hx)

theorem bounded (hd : d = 2 ∨ d = 3) (u : D.ScalarH1) (hu : D.HasTwoGrad u) :
    MemLp u.val.fst ∞ D.bulk := by
  let : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  obtain ⟨R,hR,h⟩ := iter hd u hu
  exact MemLp.of_bound (Lp.aestronglyMeasurable _) (R+1)
    (superlevel (Lp.stronglyMeasurable _).measurable hR (fun n => by
      obtain ⟨v,hv,hv',hb⟩ := h n
      exact ⟨_,hv,hv',hb⟩))

end Powers

theorem High.Reg.bounded (hd : d = 2 ∨ d = 3) {u : D.Bulk ℝ}
    (h : High.Reg 2 (High.ofL2 D u)) : MemLp u ∞ D.bulk := by
  obtain ⟨v,rfl⟩ := h.lower.exists_H1
  exact Powers.bounded hd v h.hasTwoGrad

end NavierStokes.Domain
