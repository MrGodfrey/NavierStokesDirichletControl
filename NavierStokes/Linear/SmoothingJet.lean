module

public import NavierStokes.Linear.SmoothingTensorSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # High time derivatives of a normalized adjoint on the testing window -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {n : ℕ}

theorem adjoint_time_bound (D : Domain n) (G : Background n) (p q : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    ∀ {y : D.VGraph} {v : ℝ → D.VGraph} {l : D.Path}, ‖D.massInclusion y‖ = 1 →
    Solution D.massInclusion (G.reversed D a (a+7*h/8)) a (a+7*h/8) y 0 v l →
    ∀ t ∈ Ioo a (a+3*h/4), JetBound k (v ∘ reflect a (a+7*h/8)) t (C * (h/8)⁻¹^N) := by
  obtain ⟨M,hM,hj⟩ := JetBound.compact (G.backward_smooth D) (isCompact_Icc (a := p) (b := q)) k
  obtain ⟨N,hN⟩ := time_jet_bound (V := D.VGraph) (H := D.Velocity) k
  obtain ⟨C,hC,hc⟩ := hN M hM
  let K := 1+(2+M^2)*Real.exp (M^2)
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨C*2^N*K,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))) hk,N+1,?_⟩
  intro a h ha hb hh y v l hy hv t ht
  let s := a+7*h/8
  let δ := h/8
  have hδ : 0 < δ := by unfold δ; linarith [hh.1]
  have hδ' : δ ≤ 1 := by unfold δ; linarith [hh.2]
  have hs : s ≤ q := by unfold s; linarith [hh.1]
  have hs' : s-a ≤ 1 := by unfold s; linarith [hh.2]
  have he : a+δ/2 ≤ s := by unfold δ s; linarith [hh.1]
  have hB (z : ℝ) (hz : z ∈ Icc a s) : JetBound k (G.reversed D a s) z M :=
    (hj _ (Icc_subset_Icc ha hs (reflect_mem hz))).reflect
  have hsm := G.reversed_smooth D a s
  have hr := hv.regular_mass D.massInclusion_compact D.massInclusion_injective
    (half_pos hδ) he hs' ⟨hsm.continuous.continuousOn,fun z hz => (hB z hz).base⟩
  rw [hy,mul_one] at hr
  have hi : Ioo (a+δ/2) s ⊆ Ioo a s := Ioo_subset_Ioo (by linarith) le_rfl
  have hu := (hv.localForm D.massInclusion_compact D.massInclusion_injective
    hsm contDiff_const).mono isOpen_Ioo hi
  have ht' : reflect a s t ∈ Ioo (a+δ/2) s := by
    unfold reflect δ s
    constructor <;> linarith [ht.1,ht.2,hh.1]
  have hgap : a+δ/2+δ/2 ≤ reflect a s t := by unfold reflect δ s; linarith [ht.2]
  have hn : 0 ≤ K*δ⁻¹ := mul_nonneg (zero_le_one.trans hk) (by positivity)
  have hu' := hc D.massInclusion_compact D.massInclusion_injective hsm hu
    (fun z hz => hB z (Ioo_subset_Icc_self (hi hz)))
    (fun z hz => ⟨(hr z (Ioo_subset_Icc_self hz)).trans (regularCost_le M hδ hδ'),
      JetBound.zero_fun k z hn⟩) (half_pos hδ) (by linarith) _ ht' hgap
  refine hu'.reflect.mono (le_of_eq ?_)
  change C * (δ/2)⁻¹ ^ N * (K * δ⁻¹) = C*2^N*K * δ⁻¹^(N+1)
  rw [inv_div,div_eq_mul_inv,mul_pow,pow_succ]
  ring

end Smoothing
end NavierStokes.Linear
