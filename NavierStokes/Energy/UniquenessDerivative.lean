module

public import NavierStokes.Energy.UniquenessPair
public import NavierStokes.Equations.InteriorImplication
import Mathlib.Tactic.Linarith

/-! # The absolutely continuous correction in relative kinetic energy -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {a b : ℝ} {x : D.Velocity}
  {u : D.Path} {v w : ℝ → D.VGraph} {f : ℝ → D.Velocity}

def relativeCorrection (u : D.Path) (w : ℝ → D.VGraph) (t : ℝ) : ℝ :=
  ⟪D.VEmbed (w t),D.VEmbed (w t)⟫ - 2 * ⟪u t,D.VEmbed (w t)⟫

private theorem dual_primitive_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in a..t, f s) a b := by
  have hnorm := hf.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hnorm ⊢
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hnorm ε hε
  refine ⟨δ, hδ, fun S hS hs => lt_of_le_of_lt ?_ (hd S hS hs)⟩
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hj₁, hj₂⟩ := hS.1 j hj
  have h₁ := hf.mono_set (uIcc_subset_uIcc_left hj₁)
  have h₂ := hf.mono_set (uIcc_subset_uIcc_left hj₂)
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left h₁ h₂,
    intervalIntegral.integral_interval_sub_left h₁.norm h₂.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm


private theorem dual_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℝ → E} (hab : a ≤ b) (hr : MemLp r 1 (timeMeasure a b)) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in a..t, r s) a b ∧
    ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun t => ∫ s in a..t, r s) (r t) t := by
  have hi : IntervalIntegrable r volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (memLp_one_iff_integrable.mp hr)
  exact ⟨dual_primitive_ac hi,hi.ae_hasDerivAt_integral.mono fun _ h ht => h ht a left_mem_uIcc⟩

theorem moving_correction {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u W f : ℝ → H} {w : ℝ → X} {r : ℝ → StrongDual ℝ X} {N : ℝ}
    (hab : a ≤ b) (hN : ∀ t ∈ Icc a b, ‖u t‖ ≤ N)
    (hc : ∀ z : H, ContinuousOn (fun t => ⟪u t,z⟫) (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hp : ∀ t ∈ Icc a b, W t = W a + ∫ s in Ioc a t, f s)
    (hrate : MemLp r 1 (timeMeasure a b))
    (htst : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b,
      ⟪u t,W s⟫ + (∫ q in a..t, r q) (w s) = ⟪u a,W s⟫) :
    AbsolutelyContinuousOnInterval (fun t => ⟪W t,W t⟫ - 2 * ⟪u t,W t⟫) a b ∧
      ∀ᵐ t ∂timeMeasure a b, deriv (fun t => ⟪W t,W t⟫ - 2 * ⟪u t,W t⟫) t =
        2 * (r t (w t) - ⟪u t - W t,f t⟫) := by
  let P := fun t => W a + ∫ s in a..t, f s
  have heq : EqOn P W (Icc a b) := fun t ht => by
    dsimp only [P]
    rw [intervalIntegral.integral_of_le ht.1,← hp t ht]
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hf.integrable (by norm_num))
  have h0 : AbsolutelyContinuousOnInterval (fun _ => W a) a b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  have hW : AbsolutelyContinuousOnInterval W a b :=
    (h0.add (Energy.Galerkin.primitive_ac hi)).congr (by rw [uIcc_of_le hab]; exact heq)
  let R := fun t => ∫ s in a..t, r s
  obtain ⟨hR,hr⟩ := dual_primitive hab hrate
  let F := fun t => ⟪u t,W t⟫
  have hinc (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
      F s - F t = -(R s - R t) (w t) + ⟪u s,W s - W t⟫ := by
    simp only [F,R,sub_apply,inner_sub_right]
    linarith only [htst s hs t ht, htst t ht t ht]
  have hF := Energy.ac_moving_test hab hR hW hw hN hinc
  refine ⟨(Energy.ac_inner_paths hW hW).sub (hF.const_mul 2), ?_⟩
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hi.ae_hasDerivAt_integral,hr] with t h₁ h₂ ht
  have ht' := Ioo_subset_Icc_self ht
  have hm := Icc_subset_uIcc ht'
  have hp' : HasDerivAt P (f t) t := (h₁ hm a left_mem_uIcc).const_add _
  have hw' : HasDerivAt W (f t) t := hp'.congr_of_eventuallyEq
    (heq.symm.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))
  have hr' : HasDerivAt R (r t) t := h₂ hm
  have hF' := Energy.deriv_moving_test ht hr' hw' hN (hc (f t)) (fun s hs => hinc s hs t ht')
  have hder := ((hw'.inner ℝ hw').sub (hF'.const_mul 2)).deriv
  refine hder.trans ?_
  rw [inner_sub_left,real_inner_comm (f t)]
  ring

theorem LerayHopf.relative_deriv (hd : d = 2 ∨ d = 3) (h : D.LerayHopf x 0 u a b)
    (hab : a < b) (hv : MemLp v 2 (timeMeasure a b))
    (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t)
    (hw : ContinuousOn w (Icc a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hp : ∀ t ∈ Icc a b, D.VEmbed (w t) = D.VEmbed (w a) + ∫ s in Ioc a t, f s) :
    AbsolutelyContinuousOnInterval (relativeCorrection u w) a b ∧
      ∀ᵐ t ∂timeMeasure a b, deriv (relativeCorrection u w) t =
        2 * (D.testedRate hd (w t) (v t) - ⟪u t - D.VEmbed (w t),f t⟫) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨N,hN⟩ := Pressure.weak_dual_bound h.weak
  simp only [innerSL_apply_norm] at hN
  simp only [← D.rateDual_apply]
  refine moving_correction (u := u) (W := fun t => D.VEmbed (w t))
    hab.le hN h.weak hw hf hp (D.rateDual_memLp hd hv) ?_
  intro t ht s _
  rw [intervalIntegral.integral_of_le ht.1,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    D.rateDual_integral hd hv ht.2,h.initial]
  exact h.integrated_test hd hab hv he _ (D.dense_graph_tests _) ht

end NavierStokes.Domain
