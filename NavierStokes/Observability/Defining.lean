module

public import NavierStokes.Spaces.Domain
public import NavierStokes.Spaces.Partition
import Mathlib.Tactic.Linarith

/-!
# A smooth positive defining function for the whole domain

A finite partition of unity preserves the sign in the interior and the
strictly negative normal derivative along the wall. Interior neighborhoods
have the constant defining function one.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

/-- Interior-positive sign convention. The normal in the formula is outward. -/
structure Defining (D : Domain d) where
  f : Point d → ℝ
  smooth : ContDiff ℝ ∞ f
  pos : ∀ x ∈ D.carrier, 0 < f x
  wall : ∀ x ∈ frontier D.carrier, f x = 0
  deriv : ∀ x ∈ frontier D.carrier, ∃ c : ℝ, 0 < c ∧
    ∀ v, fderiv ℝ f x v = -c * ⟪D.normal x, v⟫

theorem Defining.wall_deriv_ne (F : D.Defining) {x : Point d} (hx : x ∈ frontier D.carrier) :
    fderiv ℝ F.f x ≠ 0 := by
  obtain ⟨c,hc,h⟩ := F.deriv x hx
  intro he
  have H := h (D.normal x)
  rw [he,zero_apply,real_inner_self_eq_norm_sq,D.normal_unit hx,
    one_pow,mul_one] at H
  exact (neg_lt_zero.mpr hc).ne H.symm

private theorem chart_weight (D : Domain d) (a : closure D.carrier) :
    ∃ (U : Set (Point d)) (ρ : Point d → ℝ),
    IsOpen U ∧ a.val ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧
    (∀ x ∈ U ∩ D.carrier, 0 < ρ x) ∧
    ∀ x ∈ U ∩ frontier D.carrier, ρ x = 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ ρ x v = -c * ⟪D.normal x, v⟫ := by
  by_cases ha : a.val ∈ D.carrier
  · refine ⟨D.carrier, fun _ => 1, D.isOpen,ha,contDiffOn_const,fun _ _ => zero_lt_one,?_⟩
    rw [D.isOpen.inter_frontier_eq]
    exact fun _ h => h.elim
  have hb : a.val ∈ frontier D.carrier := D.isOpen.frontier_eq.symm ▸
    (show a.val ∈ closure D.carrier \ D.carrier from ⟨a.property,ha⟩)
  obtain ⟨U,ρ,ho,hu,hs,hi,hw⟩ := D.charts _ hb
  refine ⟨U,fun x => -ρ x,ho,hu,hs.neg,fun x hx => neg_pos.mpr ((hi x hx.1).mp hx.2),?_⟩
  intro x hx
  obtain ⟨hz,hg,hn⟩ := hw x hx
  have hp := norm_pos_iff.mpr hg
  refine ⟨neg_eq_zero.mpr hz, ‖gradient ρ x‖, hp, ?_⟩
  intro v
  rw [fderiv_fun_neg,neg_apply, ← toDual_gradient,toDual_apply_apply,
    hn,real_inner_smul_left,← mul_assoc,neg_mul, mul_inv_cancel₀ hp.ne',neg_one_mul]

private theorem weight_sum_pos {ι : Type*} (s : Finset ι) (χ f : ι → ℝ)
    (hn : ∀ i, 0 ≤ χ i) (hs : ∑ i ∈ s, χ i = 1)
    (hp : ∀ i, 0 < χ i → 0 < f i) : 0 < ∑ i ∈ s, χ i * f i := by
  have hi : ∃ i ∈ s, 0 < χ i := by
    by_contra! h
    exact one_pos.not_ge (hs ▸ (show ∑ i ∈ s, χ i ≤ 0 from Finset.sum_nonpos h))
  obtain ⟨i,hi,h⟩ := hi
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,hi,mul_pos h (hp i h)⟩
  rcases (hn j).eq_or_lt with hj | hj
  · rw [← hj,zero_mul]
  exact (mul_pos hj (hp j hj)).le

/-- A regular global defining function obtained solely from the wall charts. -/
theorem defining_exists (D : Domain d) : Nonempty D.Defining := by
  choose U ρ ho hx hs hi hw using chart_weight D
  have hcov : closure D.carrier ⊆ ⋃ i, U i := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩
  obtain ⟨s,χ,V,_,hKV,hχ,hpart⟩ := finite_smooth_partition U ho D.compact_closure hcov
  let g := fun i => χ i * ρ i
  have ht i : tsupport (g i) ⊆ U i := tsupport_mul_subset_left.trans (hχ i).2.2.1
  have hg i : ContDiff ℝ ∞ (g i) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ U i
    · exact (hχ i).1.contDiffAt.mul ((hs i).contDiffAt ((ho i).mem_nhds h))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hn : x ∉ tsupport (g i) := fun hy => h (ht i hy)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hn (x) (i) : 0 ≤ χ i x := ((hχ i).2.2.2 x).1
  have hmem (x) (i) (h : 0 < χ i x) : x ∈ U i :=
    (hχ i).2.2.1 (subset_closure (show x ∈ Function.support (χ i) from h.ne'))
  refine ⟨fun x => ∑ i ∈ s, g i x,ContDiff.sum fun i _ => hg i,?_,?_,?_⟩
  · intro x h
    exact weight_sum_pos s (fun i => χ i x) (fun i => ρ i x) (hn x)
      (hpart x (hKV (subset_closure h))) (fun i hp => hi i x ⟨hmem x i hp,h⟩)
  · intro x h
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hu : x ∈ U i
    · exact mul_eq_zero_of_right _ (hw i x ⟨hu,h⟩).1
    exact image_eq_zero_of_notMem_tsupport (fun hu' => hu (ht i hu'))
  · intro x h
    have hc (i) : ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ (g i) x v = -(χ i x * c) * ⟪D.normal x,v⟫ := by
      by_cases hu : x ∈ U i
      · obtain ⟨hz,c,hc,hc'⟩ := hw i x ⟨hu,h⟩
        refine ⟨c,hc,fun v => ?_⟩
        rw [show g i = χ i * ρ i from rfl, fderiv_mul ((hχ i).1.differentiable (by simp) x)
          (((hs i).contDiffAt ((ho i).mem_nhds hu)).differentiableAt (by simp)),
          hz,zero_smul,add_zero,smul_apply,smul_eq_mul,hc',← mul_assoc,mul_neg]
      refine ⟨1,zero_lt_one,fun v => ?_⟩
      rw [fderiv_of_notMem_tsupport ℝ (fun hy => hu (ht i hy)),
        image_eq_zero_of_notMem_tsupport (fun hy => hu ((hχ i).2.2.1 hy)),zero_mul,
        neg_zero,zero_mul,zero_apply]
    choose c hp hd using hc
    refine ⟨_,weight_sum_pos s (fun i => χ i x) c (hn x)
      (hpart x (hKV (frontier_subset_closure h))) (fun i _ => hp i),fun v => ?_⟩
    rw [fderiv_fun_sum (fun i _ => (hg i).differentiable (by simp) x),sum_apply,
      ← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hd i v

end NavierStokes.Domain
