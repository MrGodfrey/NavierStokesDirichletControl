module

public import NavierStokes.Linear.SmoothingInjection
public import NavierStokes.Linear.SmoothingMap

/-! # Uniform mixed derivative bounds passed to Lᵖ-valued time jets -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open scoped ENNReal

variable {n : ℕ} (D : Domain n) (p : ℝ≥0∞) [Fact (1 ≤ p)]

attribute [local instance] compactCarrier

def spaceExt (F : C(closure D.carrier,Point n)) (x : Point n) : Point n := by
  classical
  exact if hx : x ∈ closure D.carrier then F ⟨x,hx⟩ else 0

theorem spaceExt_eq (F : C(closure D.carrier,Point n)) {x : Point n}
    (hx : x ∈ D.carrier) : spaceExt D F x = F ⟨x,subset_closure hx⟩ := by
  simp [spaceExt,subset_closure hx]

omit [Fact (1 ≤ p)] in
theorem spaceExt_mem (F : C(closure D.carrier,Point n)) : MemLp (spaceExt D F) p D.bulk := by
  have h : ContinuousOn (spaceExt D F) (closure D.carrier) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (closure D.carrier).domRestrict (spaceExt D F) = F := by
      funext x
      change spaceExt D F x = F x
      simp [spaceExt,x.property]
    rw [he]
    exact F.continuous
  refine MemLp.of_bound ((h.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet)
    ‖F‖ ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [spaceExt_eq D F hx]
  exact F.norm_coe_le_norm _

def vol := (measureUnivNNReal D.bulk : ℝ) ^ p.toReal⁻¹

def spaceMap : C(closure D.carrier,Point n) →L[ℝ] Lp (Point n) p D.bulk := by
  let L : C(closure D.carrier,Point n) →ₗ[ℝ] Lp (Point n) p D.bulk :=
    { toFun := fun F => (spaceExt_mem D p F).toLp _
      map_add' := by
        intro F G
        apply Lp.ext
        refine (spaceExt_mem D p _).coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ ((Lp.coeFn_add _ _).trans
          ((spaceExt_mem D p F).coeFn_toLp.add (spaceExt_mem D p G).coeFn_toLp)).symm
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
        simp [spaceExt_eq D _ hx]
      map_smul' := by
        intro c F
        apply Lp.ext
        refine (spaceExt_mem D p _).coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
          (spaceExt_mem D p F).coeFn_toLp] with x hx he
        simp [he,spaceExt_eq D _ hx] }
  refine LinearMap.mkContinuous (E := C(closure D.carrier,Point n)) (F := Lp (Point n) p D.bulk)
    (σ := RingHom.id ℝ) L (vol D p) ?_
  intro F
  apply Lp.norm_le_of_ae_bound (norm_nonneg F)
  filter_upwards [(spaceExt_mem D p F).coeFn_toLp,ae_restrict_mem D.isOpen.measurableSet] with x hx hh
  change (spaceExt_mem D p F).toLp _ x = _ at hx
  exact (congrArg norm (hx.trans (spaceExt_eq D F hh))).trans_le (F.norm_coe_le_norm _)

variable {f : ℝ → Point n → Point n} {a b A : ℝ} {k : ℕ}

def spatialPath (hf : ContDiff ℝ ∞ f.uncurry) :=
  spaceMap D p ∘ Potential.slice (closure D.carrier) hf

theorem spatialPath_ae (hf : ContDiff ℝ ∞ f.uncurry) (t : ℝ) :
    ⇑(spatialPath D p hf t) =ᵐ[D.bulk] f t := by
  refine (spaceExt_mem D p _).coeFn_toLp.trans ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact spaceExt_eq D _ hx

theorem spatialPath_jet (hf : ContDiff ℝ ∞ f.uncurry) (hA : 0 ≤ A)
    (hs : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ t ∉ K, f t = 0)
    (hb : ∀ t ∈ Ioo a b, ∀ x ∈ closure D.carrier, JetBound k (fun s => f s x) t A) :
    CompactJet a b k (‖spaceMap D p‖*A) (spatialPath D p hf) := by
  have hc := Potential.slice_smooth (K := closure D.carrier) hf
  refine ⟨(spaceMap D p).contDiff.comp hc,?_,fun t ht => ?_⟩
  · obtain ⟨K,hK,hi,he⟩ := hs
    refine (closure_minimal ?_ hK.isClosed).trans hi
    intro t h
    by_contra hn
    apply h
    apply Lp.ext
    exact (spatialPath_ae D p hf t).trans (he t hn ▸ (Lp.coeFn_zero _ _ _).symm)
  refine JetBound.map (f := Potential.slice (closure D.carrier) hf) ?_ hc.contDiffAt _
  intro l hl
  refine ContinuousMultilinearMap.opNorm_le_bound hA fun v => ?_
  apply (ContinuousMap.norm_le _ (mul_nonneg hA (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro x
  let L : C(closure D.carrier,Point n) →L[ℝ] Point n := ContinuousMap.evalCLM ℝ x
  have he := L.iteratedFDeriv_comp_left (x := t) hc.contDiffAt (i := l) (by simp)
  have hx := (iteratedFDeriv ℝ l (L ∘ Potential.slice (closure D.carrier) hf) t).le_opNorm v
  refine (congrArg norm (congrArg (fun F : ℝ [×l]→L[ℝ] Point n => F v) he.symm)).trans_le
    (hx.trans (mul_le_mul_of_nonneg_right (hb t ht x x.property l hl)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)))


end Smoothing
end NavierStokes.Linear
