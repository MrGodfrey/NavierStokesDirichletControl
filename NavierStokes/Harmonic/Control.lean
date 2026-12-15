module

public import NavierStokes.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A frequency scaled right-hand side with a primitive

Only the residual f - p' has to be small as a functional on the
form space. In particular, this formulation also admits a spatially
concentrated residual estimated by a Hardy inequality. -/

@[expose] public section

open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Harmonic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {ω M : ℝ} {P : ℝ → H →L[ℝ] H}


structure Budget (i : V →L[ℝ] H) (δ K : ℝ) (f p r : H) : Prop where
  nonneg : 0 ≤ K
  small : ‖p‖ ≤ δ * K
  force : δ * ‖f‖ ≤ K
  derivative : δ * ‖r‖ ≤ K
  dual : ∀ v, ⟪i v,f-r⟫ ≤ K * ‖v‖

namespace Budget

variable {K L : ℝ} {f p r g q s : H}
omit [CompleteSpace V] [CompleteSpace H]

theorem mono (h : Budget i δ K f p r) (hδ : 0 ≤ δ) (hK : K ≤ L) :
    Budget i δ L f p r := by
  exact ⟨h.nonneg.trans hK,h.small.trans (mul_le_mul_of_nonneg_left hK hδ),
    h.force.trans hK,h.derivative.trans hK,fun v =>
    (h.dual v).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg v))⟩

theorem add (h : Budget i δ K f p r) (k : Budget i δ L g q s) (hδ : 0 ≤ δ) :
    Budget i δ (K+L) (f+g) (p+q) (r+s) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,?_,?_,?_,fun v => ?_⟩
  · rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add h.small k.small)
  · exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ).trans
      (by rw [mul_add]; exact add_le_add h.force k.force)
  · exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ).trans
      (by rw [mul_add]; exact add_le_add h.derivative k.derivative)
  · rw [add_sub_add_comm,inner_add_right,add_mul]
    exact add_le_add (h.dual v) (k.dual v)

theorem zero : Budget i δ 0 0 0 0 := by
  constructor <;> simp

theorem sum {ι : Type*} {F P R : ι → H} (hδ : 0 ≤ δ)
    (h : ∀ j, Budget i δ K (F j) (P j) (R j)) (U : Finset ι) :
    Budget i δ (U.card * K) (∑ j ∈ U, F j) (∑ j ∈ U, P j) (∑ j ∈ U, R j) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using (zero (i := i) (δ := δ))
  | @insert j U hj ih =>
    simp only [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Finset.sum_insert hj]
    rw [add_comm (U.card * K)]
    exact (h j).add ih hδ

theorem of_norm (hi : ∀ v, ‖i v‖ ≤ ‖v‖) (hd : δ ∈ Ioc 0 1) (hf : ‖f‖ ≤ K) :
    Budget i δ K f 0 0 := by
  have hk := (norm_nonneg _).trans hf
  refine ⟨hk,by rw [norm_zero]; exact mul_nonneg hd.1.le hk,
    (mul_le_of_le_one_left (norm_nonneg _) hd.2).trans hf,by simpa,fun v => ?_⟩
  rw [sub_zero,mul_comm K]
  exact (real_inner_le_norm _ _).trans (mul_le_mul (hi v) hf (norm_nonneg _) (norm_nonneg _))

end Budget

end NavierStokes.Harmonic
