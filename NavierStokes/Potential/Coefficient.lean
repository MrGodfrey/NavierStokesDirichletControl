module

public import NavierStokes.Potential.Parameter
public import NavierStokes.Potential.Distribution

/-!
# Smooth dependence of multiplication operators on spatial coefficients
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set Filter MeasureTheory NavierStokes.Potential
open scoped RealInnerProductSpace ContDiff ENNReal

variable {d : ℕ} (D : Domain d)

local instance compactCarrier : CompactSpace (closure D.carrier) :=
  isCompact_iff_compactSpace.mp D.compact_closure

def coefficientExt (F : C(closure D.carrier,ℝ)) (x : Point d) : ℝ := by
  classical
  exact if hx : x ∈ closure D.carrier then F ⟨x,hx⟩ else 0

theorem coefficientExt_eq (F : C(closure D.carrier,ℝ)) {x : Point d}
    (hx : x ∈ D.carrier) : D.coefficientExt F x = F ⟨x,subset_closure hx⟩ := by
  simp [coefficientExt,subset_closure hx]

theorem coefficientExt_bound (F : C(closure D.carrier,ℝ)) :
    ∀ᵐ x ∂D.bulk, ‖D.coefficientExt F x‖ ≤ ‖F‖ := by
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [D.coefficientExt_eq F hx]
  exact F.norm_coe_le_norm _

theorem coefficientExt_mem (F : C(closure D.carrier,ℝ)) :
    MemLp (D.coefficientExt F) ∞ D.bulk := by
  have h : ContinuousOn (D.coefficientExt F) (closure D.carrier) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (closure D.carrier).domRestrict (D.coefficientExt F) = F := by
      funext x
      change D.coefficientExt F x = F x
      simp [coefficientExt,x.property]
    rw [he]
    exact F.continuous
  exact MemLp.of_bound ((h.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet)
    ‖F‖ (D.coefficientExt_bound F)

def coefficientL : C(closure D.carrier,ℝ) →L[ℝ] Lp ℝ ∞ D.bulk := by
  let L : C(closure D.carrier,ℝ) →ₗ[ℝ] Lp ℝ ∞ D.bulk :=
    { toFun := fun F => (D.coefficientExt_mem F).toLp _
      map_add' := by
        intro F G
        apply Lp.ext
        refine (D.coefficientExt_mem _).coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ ((Lp.coeFn_add _ _).trans
          ((D.coefficientExt_mem F).coeFn_toLp.add (D.coefficientExt_mem G).coeFn_toLp)).symm
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
        simp [D.coefficientExt_eq _ hx]
      map_smul' := by
        intro c F
        apply Lp.ext
        refine (D.coefficientExt_mem _).coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
          (D.coefficientExt_mem F).coeFn_toLp] with x hx he
        simp [he,D.coefficientExt_eq _ hx] }
  refine LinearMap.mkContinuous (E := C(closure D.carrier,ℝ)) (F := Lp ℝ ∞ D.bulk)
    (σ := RingHom.id ℝ) L 1 ?_
  intro F
  have he : ∀ᵐ x ∂D.bulk, ‖L F x‖ ≤ ‖F‖ := by
    filter_upwards [(D.coefficientExt_mem F).coeFn_toLp,D.coefficientExt_bound F] with x hx hh
    exact (congrArg norm hx).trans_le hh
  simpa using Lp.norm_le_of_ae_bound (norm_nonneg F) he

def coefficient : C(closure D.carrier,ℝ) →L[ℝ] D.Bulk ℝ →L[ℝ] D.Bulk ℝ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).holderL D.bulk ∞ 2 2) ∘L D.coefficientL

theorem coefficient_ae (F : C(closure D.carrier,ℝ)) (u : D.Bulk ℝ) :
    ⇑(D.coefficient F u) =ᵐ[D.bulk] fun x => D.coefficientExt F x * u x := by
  refine ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).coeFn_holder (r := 2)
    ((D.coefficientExt_mem F).toLp _) u).trans ?_
  filter_upwards [(D.coefficientExt_mem F).coeFn_toLp] with x hx
  rw [hx]
  rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → Point d → ℝ}

def mulFamily (hf : ContDiff ℝ ∞ f.uncurry) (p : P) : D.Bulk ℝ →L[ℝ] D.Bulk ℝ :=
  D.coefficient (slice (closure D.carrier) hf p)

theorem mulFamily_smooth (hf : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (D.mulFamily hf) :=
  D.coefficient.contDiff.comp (slice_smooth hf)

theorem mulFamily_ae (hf : ContDiff ℝ ∞ f.uncurry) (p : P) (u : D.Bulk ℝ) :
    ⇑(D.mulFamily hf p u) =ᵐ[D.bulk] fun x => f p x * u x := by
  refine (D.coefficient_ae _ _).trans ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [D.coefficientExt_eq _ hx]
  rfl

end
end NavierStokes.Domain
