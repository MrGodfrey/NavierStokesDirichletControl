module

public import NavierStokes.Linear.Adjoint
public import NavierStokes.Strong.Difference
public import NavierStokes.Spaces.ConvectionSkew

/-!
# Agreement of the forward drift with the physical linearization
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Domain.High

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)

theorem trilinear_coords (u z v : D.VGraph) :
    D.trilinear hd u z v =
      ∑ i, ∑ j, ⟪gradL D i j z,D.componentBulk i
        (D.flux j (D.VEmbedFour hd u) (D.VEmbedFour hd v))⟫ := by
  rw [D.trilinear_eq_mixed,D.mixedTrilinear_inner,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact D.velocity_inner_components _ _

theorem flux_component_ae (i j : Fin d) (u v : D.VGraph) :
    ⇑(D.componentBulk i (D.flux j (D.VEmbedFour hd u) (D.VEmbedFour hd v))) =ᵐ[D.bulk]
      fun x => D.massInclusion u x j * D.massInclusion v x i := by
  filter_upwards [D.componentBulk_ae i (D.flux j (D.VEmbedFour hd u) (D.VEmbedFour hd v)),
    D.flux_ae j (D.VEmbedFour hd u) (D.VEmbedFour hd v),D.VEmbedFour_ae hd u,
    D.VEmbedFour_ae hd v] with x hx hf hu hv
  rw [hx,hf,hu,hv,PiLp.smul_apply,smul_eq_mul]
  rfl

namespace Background

variable (B : Background d) {t : ℝ} {u : D.VGraph}

theorem left_pair (hu : ⇑(D.massInclusion u) =ᵐ[D.bulk] fun x => B.field (t,x))
    (v z : D.VGraph) :
    D.trilinear hd u z v = ∑ i, ∑ j,
      ⟪valL D i v,coeffL2 D (B.col j t) (gradL D i j z)⟫ := by
  rw [trilinear_coords]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← coeff_inner,real_inner_comm (gradL D i j z)]
  congr 1
  apply Lp.ext
  filter_upwards [flux_component_ae D hd i j u v,coeffL2_ae (B.col j t) (valL D i v),
    valL_ae D i v,hu] with x hx ha hv hu'
  rw [hx,ha,hv,hu']
  rfl

theorem right_pair (hu : ⇑(D.massInclusion u) =ᵐ[D.bulk] fun x => B.field (t,x))
    (v z : D.VGraph) :
    D.trilinear hd v z u = ∑ i, ∑ j,
      ⟪valL D j v,coeffL2 D (B.col i t) (gradL D i j z)⟫ := by
  rw [trilinear_coords]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← coeff_inner,real_inner_comm (gradL D i j z)]
  congr 1
  apply Lp.ext
  filter_upwards [flux_component_ae D hd i j v u,coeffL2_ae (B.col i t) (valL D j v),
    valL_ae D j v,hu] with x hx ha hv hu'
  rw [hx,ha,hv,hu',mul_comm]
  rfl

set_option maxHeartbeats 450000 in
theorem linearizes_at (hu : ⇑(D.massInclusion u) =ᵐ[D.bulk] fun x => B.field (t,x))
    (v z : D.VGraph) :
    ⟪D.massInclusion z,B.forward D t v⟫ = ⟪D.massInclusion z,D.massInclusion v⟫ -
      D.trilinear hd u v z - D.trilinear hd v u z := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  rw [D.trilinear_skew hd u v z,D.trilinear_skew hd v u z,
    B.left_pair D hd hu v z,B.right_pair D hd hu v z,B.forward_pair D t v z]
  simp only [Finset.sum_add_distrib,sub_neg_eq_add,add_assoc]

theorem linearizes {a b : ℝ} {U : ℝ → D.VGraph}
    (hU : ∀ t ∈ Ioo a b, ⇑(D.massInclusion (U t)) =ᵐ[D.bulk] fun x => B.field (t,x)) :
    Strong.Linearizes hd (B.forward D) U a b := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact B.linearizes_at D hd (hU t ht)

end Background
end NavierStokes.Linear
