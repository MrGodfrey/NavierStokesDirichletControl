module

public import NavierStokes.Potential.Parameter
public import NavierStokes.Pressure.Convection
public import NavierStokes.Spaces.VParts

/-!
# L² multiplication by matrix matrixCoeffs, linear in a continuous field on the closure
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set Filter MeasureTheory NavierStokes.Potential
open scoped RealInnerProductSpace ContDiff ENNReal

variable {d : ℕ} (D : Domain d)

local instance compactCarrier : CompactSpace (closure D.carrier) :=
  isCompact_iff_compactSpace.mp D.compact_closure

def matrixCoeffExt (F : C(closure D.carrier,SpatialEnd d)) (x : Point d) : SpatialEnd d := by
  classical
  exact if hx : x ∈ closure D.carrier then F ⟨x,hx⟩ else 0

theorem matrixCoeffExt_eq (F : C(closure D.carrier,SpatialEnd d)) {x : Point d}
    (hx : x ∈ D.carrier) : D.matrixCoeffExt F x = F ⟨x,subset_closure hx⟩ := by
  simp [matrixCoeffExt,subset_closure hx]

theorem matrixCoeffExt_bound (F : C(closure D.carrier,SpatialEnd d)) :
    ∀ᵐ x ∂D.bulk, ‖D.matrixCoeffExt F x‖ ≤ ‖F‖ := by
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [D.matrixCoeffExt_eq F hx]
  exact F.norm_coe_le_norm _

theorem matrixCoeffExt_mem (F : C(closure D.carrier,SpatialEnd d)) :
    MemLp (D.matrixCoeffExt F) ∞ D.bulk := by
  have h : ContinuousOn (D.matrixCoeffExt F) (closure D.carrier) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (closure D.carrier).domRestrict (D.matrixCoeffExt F) = F := by
      funext x
      change D.matrixCoeffExt F x = F x
      simp [matrixCoeffExt,x.property]
    rw [he]
    exact F.continuous
  exact MemLp.of_bound ((h.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet)
    ‖F‖ (D.matrixCoeffExt_bound F)

def matrixCoeffL : C(closure D.carrier,SpatialEnd d) →L[ℝ] Lp (SpatialEnd d) ∞ D.bulk := by
  let L : C(closure D.carrier,SpatialEnd d) →ₗ[ℝ] Lp (SpatialEnd d) ∞ D.bulk :=
    { toFun := fun F => (D.matrixCoeffExt_mem F).toLp _
      map_add' := by
        intro F G
        apply Lp.ext
        refine (D.matrixCoeffExt_mem _).coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ ((Lp.coeFn_add _ _).trans
          ((D.matrixCoeffExt_mem F).coeFn_toLp.add (D.matrixCoeffExt_mem G).coeFn_toLp)).symm
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
        simp [D.matrixCoeffExt_eq _ hx]
      map_smul' := by
        intro c F
        apply Lp.ext
        refine (D.matrixCoeffExt_mem _).coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
          (D.matrixCoeffExt_mem F).coeFn_toLp] with x hx he
        simp [he,D.matrixCoeffExt_eq _ hx] }
  refine LinearMap.mkContinuous (E := C(closure D.carrier,SpatialEnd d)) (F := Lp (SpatialEnd d) ∞ D.bulk)
    (σ := RingHom.id ℝ) L 1 ?_
  intro F
  have he : ∀ᵐ x ∂D.bulk, ‖L F x‖ ≤ ‖F‖ := by
    filter_upwards [(D.matrixCoeffExt_mem F).coeFn_toLp,D.matrixCoeffExt_bound F] with x hx hh
    exact (congrArg norm hx).trans_le hh
  simpa using Lp.norm_le_of_ae_bound (norm_nonneg F) he

def matrixCoeff : C(closure D.carrier,SpatialEnd d) →L[ℝ] D.Velocity →L[ℝ] D.Velocity :=
  ((ContinuousLinearMap.id ℝ (SpatialEnd d)).holderL D.bulk ∞ 2 2) ∘L D.matrixCoeffL

theorem matrixCoeff_ae (F : C(closure D.carrier,SpatialEnd d)) (u : D.Velocity) :
    ⇑(D.matrixCoeff F u) =ᵐ[D.bulk] fun x => D.matrixCoeffExt F x (u x) := by
  refine ((ContinuousLinearMap.id ℝ (SpatialEnd d)).coeFn_holder (r := 2)
    ((D.matrixCoeffExt_mem F).toLp _) u).trans ?_
  filter_upwards [(D.matrixCoeffExt_mem F).coeFn_toLp] with x hx
  rw [hx]
  rfl


theorem matrixCoeff_bound {M : ℝ} (hM : 0 ≤ M) (F : C(closure D.carrier,SpatialEnd d))
    (h : ∀ x (hx : x ∈ D.carrier), ‖F ⟨x,subset_closure hx⟩‖ ≤ M) :
    ‖D.matrixCoeff F‖ ≤ M := by
  apply (D.matrixCoeff F).opNorm_le_bound hM
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [D.matrixCoeff_ae F u,ae_restrict_mem D.isOpen.measurableSet] with x he hx
  rw [he,D.matrixCoeffExt_eq F hx]
  exact ((F _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _))

end
end NavierStokes.Domain
