module

public import NavierStokes.Strong.RegularWindow
public import NavierStokes.Control.VectorExtension
public import NavierStokes.Potential.MotionLift
import Mathlib.Tactic.Linarith

/-! # An ambient velocity and pressure for the prescribed free trajectory

Enlarging the time window before extending the pair makes the pointwise
equation valid also at the two original endpoints. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong Remainder

variable {d : ℕ} {D : Domain d} {v : D.Path} {s t T : ℝ}

private theorem interior_equation {W : ℝ → Point d → Point d} {p : ℝ → Point d → ℝ}
    {r : ℝ} {x : Point d} (hw : ContDiffOn ℝ ∞ (W r) D.carrier)
    (hd : DifferentiableAt ℝ (fun u => W u x) r) (hx : x ∈ D.carrier)
    (h : ∀ i, deriv (fun u => W u x i) r +
        (partialOn D i (p r) x -
          ∑ j, partialOn D j (partialOn D j (fun y => W r y i)) x) +
        (∑ j, W r x j * partialOn D j (fun y => W r y i) x) = 0) :
    D.pointNS W p r x = 0 := by
  apply PiLp.ext
  intro i
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
  have ht : deriv (fun u => W u x i) r = deriv (fun u => W u x) r i :=
    (L.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv
  have hp : gradient (p r) x i = partialOn D i (p r) x := by
    rw [partialOn,fderivWithin_of_mem_nhds
      (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure),← inner_gradient_left]
    simp [-inner_gradient_left,axis,EuclideanSpace.inner_single_right]
  have hl : D.vectorLaplace (W r) x i =
      ∑ j, partialOn D j (partialOn D j (fun y => W r y i)) x := by
    rw [D.vectorLaplace_eq _ hx]
    change L _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (vector_partial_twice hw hx i j).symm
  have hc : fderiv ℝ (W r) x (W r x) i =
      ∑ j, W r x j * partialOn D j (fun y => W r y i) x := by
    change L (fderiv ℝ (W r) x (W r x)) = _
    conv_lhs => rw [← sum_axis (W r x),map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul,smul_eq_mul,vector_partial hw hx]
    rfl
  rw [pointNS,PiLp.add_apply,PiLp.add_apply,PiLp.sub_apply,PiLp.zero_apply,
    ← ht,hp,hl,hc]
  linarith only [h i]

private theorem larger_interval {I : Set ℝ} (ho : IsOpen I) (hi : Icc s t ⊆ I)
    (hs : s < t) : ∃ a b, a < s ∧ t < b ∧ Ioo a b ⊆ I := by
  obtain ⟨a,c,⟨ha,hc⟩,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hi (left_mem_Icc.mpr hs.le)))
  obtain ⟨e,b,⟨he,hb⟩,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hi (right_mem_Icc.mpr hs.le)))
  refine ⟨a,b,ha,hb,fun u hu => ?_⟩
  rcases lt_or_ge u s with h|h
  · exact h₁ ⟨hu.1,h.trans hc⟩
  rcases lt_or_ge t u with h'|h'
  · exact h₂ ⟨he.trans h',hu.2⟩
  exact hi ⟨h,h'⟩

theorem reference (hw : RegularWindow D v s t T) (hs : s < t) :
    ∃ (G : Background d) (P : ℝ → Point d → ℝ), ContDiff ℝ ∞ P.uncurry ∧
      (∀ r ∈ Icc s t, D.SmoothSolenoidal (G.slice r)) ∧
      (∀ r ∈ Icc s t, ∀ x ∈ frontier D.carrier, G.slice r x = 0) ∧
      (∀ r ∈ Icc s t, ∀ x ∈ D.carrier, D.pointNS G.slice P r x = 0) ∧
      (∀ r ∈ Icc s t, ⇑(v r) =ᵐ[D.bulk] G.slice r) := by
  obtain ⟨I,p,ho,hi,_,hu,hp,h⟩ := hw.classical
  obtain ⟨a,b,ha,hb,hab⟩ := larger_interval ho hi hs
  let W := Function.curry (field v)
  let q := Function.curry p
  obtain ⟨V,P,hV,hP,_,_,he⟩ := D.extend_pair (U := W) (p := q)
    (hu.mono (prod_mono hab Subset.rfl)) (hp.mono (prod_mono hab Subset.rfl)) ha hb
  let G : Background d := ⟨V.uncurry,hV⟩
  have hW (r) (hr : r ∈ Icc s t) : ContDiffOn ℝ ∞ (W r) D.carrier :=
    hu.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨hi hr,subset_closure hx⟩)
  refine ⟨G,P,hP,?_,?_,?_,?_⟩
  · intro r hr
    refine SmoothSolenoidal.of_piola (G.slice_smooth r).contDiffOn ?_
    intro x hx
    change Piola.div (V r) x = 0
    rw [← ((he r hr).2.2 x hx).2,Piola.div,Piola.tr_eq_sum]
    refine Eq.trans ?_ ((h r (hi hr)).2.2 x (subset_closure hx)).1
    exact Finset.sum_congr rfl fun i _ => (vector_partial (hW r hr) hx i i).symm
  · intro r hr x hx
    exact ((he r hr).1 (frontier_subset_closure hx)).symm.trans ((h r (hi hr)).2.1 x hx)
  · intro r hr x hx
    have hd : ContDiffOn ℝ ∞ (fun u => W u x) I :=
      hu.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hz => ⟨hz,subset_closure hx⟩)
    exact ((he r hr).2.2 x hx).1.symm.trans (interior_equation (hW r hr)
      ((hd.contDiffAt (ho.mem_nhds (hi hr))).differentiableAt (by simp))
      hx ((h r (hi hr)).2.2 x (subset_closure hx)).2)
  · intro r hr
    refine (h r (hi hr)).1.symm.trans ?_
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (he r hr).1 (subset_closure hx)

end NavierStokes.Linear.Boundary
