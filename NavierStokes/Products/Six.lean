module

public import NavierStokes.Products.Holder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sixth-power bounds for one derivative

For a fixed H² scalar u, the zeroth and first derivatives are in L⁶.
We also record the constants needed to iterate squaring.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

noncomputable section

namespace NavierStokes.Domain

open Products

variable {d : ℕ} {D : Domain d} {M A : ℝ}

theorem scalar_six (D : Domain d) (hd : d = 2 ∨ d = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : D.ScalarH1,
      MemLp u.val.fst 6 D.bulk ∧ lpNorm u.val.fst 6 D.bulk ≤ C * ‖u‖ := by
  obtain ⟨C,hC,h⟩ := D.sobolev_six_H1 ℝ hd
  refine ⟨C,hC,fun u => ⟨(h u).trans_lt
    ENNReal.ofReal_lt_top,?_⟩⟩
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h u)
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

theorem scalar_norm_bound (u : D.ScalarH1) (hM : 0 ≤ M)
    (hu : ‖u.val.fst‖ ≤ M) (hg : ∀ i, ‖u.val.snd i‖ ≤ M) :
    ‖u‖ ≤ Real.sqrt (1+d) * M := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  change ‖u.val‖ ^ 2 ≤ _
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hg i) 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul,one_mul]

namespace Powers

structure Base (D : Domain d) (u : D.ScalarH1) (A : ℝ) : Prop where
  one : 1 ≤ A
  const : lpNorm (fun _ : Point d => (1:ℝ)) 6 D.bulk ≤ A
  mem : ∀ i, MemLp (u.val.snd i) 6 D.bulk
  bound : ∀ i, lpNorm (u.val.snd i) 6 D.bulk ≤ A

theorem base_exists (hd : d = 2 ∨ d = 3) (u : D.ScalarH1) (hu : D.HasTwoGrad u) :
    ∃ A, Base D u A := by
  let c := lpNorm (fun _ : Point d => (1:ℝ)) 6 D.bulk
  let g := fun i => lpNorm (u.val.snd i) 6 D.bulk
  have hc : 0 ≤ c := lpNorm_nonneg
  have hg (i : Fin d) : 0 ≤ g i := lpNorm_nonneg
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hg i)
  obtain ⟨C,hC,h⟩ := D.scalar_six hd
  refine ⟨1+c+∑ i, g i,?_,?_,?_,?_⟩
  · linarith
  · change c ≤ _
    linarith
  · intro i
    obtain ⟨v,hv⟩ := hu i
    rw [← hv]
    exact (h v).1
  · intro i
    exact (Finset.single_le_sum (f := g) (fun j _ => hg j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by positivity))

def Step (D : Domain d) (u v : D.ScalarH1) (n : ℕ) : Prop :=
  (⇑v.val.fst =ᵐ[D.bulk] fun x => u.val.fst x ^ (2^n : ℕ)) ∧
    ∀ i, ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤
      (4:ℝ)^n * ((1+‖v.val.fst x‖) * ‖u.val.snd i x‖)

theorem step_zero (u : D.ScalarH1) : Step D u u 0 := by
  refine ⟨by simp,fun i => ae_of_all _ fun x => ?_⟩
  rw [pow_zero,one_mul,add_mul,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem step_next {u v z : D.ScalarH1} {n : ℕ} (h : Step D u v n)
    (hz : ⇑z.val.fst =ᵐ[D.bulk] fun x => v.val.fst x * v.val.fst x)
    (hg : ∀ i, ⇑(z.val.snd i) =ᵐ[D.bulk] fun x => 2 * (v.val.fst x * v.val.snd i x)) :
    Step D u z (n+1) := by
  constructor
  · filter_upwards [h.1,hz] with x hx he
    rw [he,hx,pow_succ,pow_mul,sq]
  · intro i
    filter_upwards [h.2 i,hz,hg i] with x hx he hd
    rw [hd,he,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
      (norm_nonneg (v.val.fst x))) (by norm_num : (0:ℝ) ≤ 2)
    refine h'.trans ?_
    have hp : 2*‖v.val.fst x‖*(1+‖v.val.fst x‖) ≤ 4*(1+‖v.val.fst x‖*‖v.val.fst x‖) := by
      nlinarith [sq_nonneg (‖v.val.fst x‖-1)]
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hp
      (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n) (norm_nonneg (u.val.snd i x)))]

end Powers
end NavierStokes.Domain
