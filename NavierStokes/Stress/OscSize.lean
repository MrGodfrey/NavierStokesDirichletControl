module

public import NavierStokes.Stress.OscAdmissible
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers

def size (A : Point d → Point d) (x : Point d) := ‖A x‖ + ‖fderiv ℝ A x‖

theorem size_nonneg (A : Point d → Point d) (x : Point d) : 0 ≤ size A x :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem size_add {A B : Point d → Point d} (ha : ContDiff ℝ ∞ A)
    (hb : ContDiff ℝ ∞ B) (x : Point d) : size (A+B) x ≤ size A x + size B x := by
  rw [size,Pi.add_apply,fderiv_add (ha.differentiable (by simp) x)
    (hb.differentiable (by simp) x),size,size,add_add_add_comm ‖A x‖]
  exact add_le_add (norm_add_le _ _) (norm_add_le _ _)

theorem size_joint {U : Field d} (h : Regular U) :
    Continuous (fun z : SpaceTime d => size (U z.1) z.2) :=
  (show ContDiff ℝ ∞ (Function.uncurry U) from h).continuous.norm.add
    (spatial_smooth h).continuous.norm

theorem size_bound (D : Domain d) (a b : ℝ) {U : Field d} (h : Regular U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier, size (U t) x ≤ M := by
  obtain ⟨M,hm⟩ := (isCompact_Icc.prod D.compact_closure).exists_bound_of_continuousOn
    (s := Icc a b ×ˢ closure D.carrier) (size_joint h).continuousOn
  exact ⟨|M|,abs_nonneg _,fun t ht x hx => (le_abs_self _).trans
    ((hm (t,x) ⟨ht,hx⟩).trans (le_abs_self M))⟩

theorem heat_bound (D : Domain d) (a b : ℝ) {U : Field d} (h : Regular U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier, ‖heat D U t x‖ ≤ M := by
  have hh : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ closure D.carrier) :=
    (show ContDiff ℝ ∞ (Function.uncurry U) from h).contDiffOn
  have hc := ((D.timeDeriv_joint hh).sub (D.vectorLaplace_joint hh)).continuousOn
  obtain ⟨M,hm⟩ := (isCompact_Icc.prod D.compact_closure).exists_bound_of_continuousOn
    (s := Icc a b ×ˢ closure D.carrier) (hc.mono (prod_mono (subset_univ _) (Subset.refl _)))
  exact ⟨|M|,abs_nonneg _,fun t ht x hx => (hm (t,x) ⟨ht,hx⟩).trans (le_abs_self _)⟩

variable {ι : Type} [Fintype ι]

theorem size_synthesis (c : ι → ℝ) {A : ι → Point d → Point d}
    (ha : ∀ i, ContDiff ℝ ∞ (A i)) (x : Point d) :
    size (synthesis c A) x ≤ ∑ i, ‖c i‖ * size (A i) x := by
  have he : fderiv ℝ (synthesis c A) x = ∑ i, c i • fderiv ℝ (A i) x := by
    apply ContinuousLinearMap.ext
    intro v
    rw [synthesis_deriv c ha]
    simp only [sum_apply,smul_apply]
  rw [size,he,synthesis]
  apply (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans
  simp only [norm_smul,size,mul_add,Finset.sum_add_distrib,le_refl]

theorem signal_size (n : ι → ℕ) (W : ι → Wave D I Q j) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier,
      size (signal n W δ t) x ≤ M := by
  choose M hM hm using fun i => size_bound D a b (U := (W i).A) (W i).smooth
  refine ⟨∑ i, M i,Finset.sum_nonneg fun i _ => hM i,?_⟩
  intro δ t ht x hx
  apply (size_synthesis (fun i => cosine (n i) (angle δ t))
    (A := fun i => (W i).A t) (fun i => Regular.slice (W i).smooth t) x).trans
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_of_le_one_left (size_nonneg _ _)
    (show ‖cosine (n i) (angle δ t)‖ ≤ 1 by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).trans
    (hm i t ht x hx)

theorem fast_size (D : Domain d) (c : FourierSum d ι) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier,
      size (fast c δ t) x ≤ M * δ := by
  choose K hK hk using fun i => (c.trig i).bounded
  choose M hM hm using fun i => size_bound D a b (U := c.F i) (c.smooth i)
  refine ⟨∑ i, K i * M i,Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (hM i),?_⟩
  intro δ hδ h₁ t ht x hx
  apply (size_synthesis (fun i => waveWeight c δ i t)
    (A := fun i => c.F i t) (fun i => Regular.slice (c.smooth i) t) x).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [waveWeight,norm_mul,Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos hδ),mul_assoc,
    mul_comm _ δ]
  exact mul_le_mul (show δ^2 ≤ δ by rw [sq];exact mul_le_of_le_one_right hδ.le h₁)
    (mul_le_mul (hk _ _) (hm i t ht x hx) (size_nonneg _ _) (hK i))
    (mul_nonneg (norm_nonneg _) (size_nonneg _ _)) hδ.le

theorem slow_size (D : Domain d) (c : FourierSum d ι) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier,
      ‖slowHeat D c t θ x‖ ≤ M := by
  choose K hK hk using fun i => (c.trig i).bounded
  choose M hM hm using fun i => heat_bound D a b (U := c.F i) (c.smooth i)
  refine ⟨∑ i, K i * M i,Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (hM i),?_⟩
  intro θ t ht x hx
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul]
  exact mul_le_mul (hk _ _) (hm i t ht x hx) (norm_nonneg _) (hK i)

end
end NavierStokes.Stress.Osc
