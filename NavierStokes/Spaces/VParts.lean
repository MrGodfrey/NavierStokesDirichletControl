module

public import NavierStokes.Spaces.HDensity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Integration by parts for zero-trace graph elements

A smooth field of linear maps may meet the boundary. The test identity extends
from compactly supported smooth jets by continuity of the two L² pairings.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

/-- A continuous matrix field on the closure acts by multiplication on L². -/
abbrev SpatialEnd (d : ℕ) := Point d →L[ℝ] Point d

variable (D) {A : Point d → SpatialEnd d}

/-- The integral of the matrix field applied to an L² vector field. -/
def matrixPair (ha : Continuous A) : D.Velocity →L[ℝ] Point d :=
  (ContinuousLinearMap.id ℝ (SpatialEnd d)).lpPairing D.bulk 2 2
    ((D.continuous_mem_bulk ha).toLp _)

theorem matrixPair_apply (ha : Continuous A) (u : D.Velocity) :
    D.matrixPair ha u = ∫ x, A x (u x) ∂D.bulk := by
  rw [matrixPair,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(D.continuous_mem_bulk ha).coeFn_toLp] with x hx
  rw [hx]
  rfl

theorem matrix_memLp (ha : Continuous A) (u : D.Velocity) :
    MemLp (fun x => A x (u x)) 2 D.bulk := by
  obtain ⟨M,hM⟩ := D.compact_closure.exists_bound_of_continuousOn ha.continuousOn
  have hc : Continuous (fun z : SpatialEnd d × Point d => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (Lp.memLp u).of_le_mul (c := M) (hc.comp_aestronglyMeasurable
    (ha.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable _))) ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact ((A x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hM x (subset_closure hx)) (norm_nonneg _))

theorem matrix_integrable (ha : Continuous A) (u : D.Velocity) :
    Integrable (fun x => A x (u x)) D.bulk := by
  have : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  exact (D.matrix_memLp ha u).integrable (by norm_num)

private theorem compact_integrable {F : Point d → Point d} (ha : Continuous A)
    (hc : Continuous F) (hf : HasCompactSupport F) :
    Integrable (fun x => A x (F x)) := by
  apply (ha.clm_apply hc).integrable_of_hasCompactSupport
  exact hf.mono fun x hx h => hx (by simp only [h,map_zero])

variable {D}

theorem compactJets_matrix_parts {z : D.Jet (Point d)} (hz : z ∈ D.compactJets (Point d))
    (ha : ContDiff ℝ ∞ A) (i : Fin d) :
    (∫ x, A x (z.snd i x) ∂D.bulk) = - ∫ x, fderiv ℝ A x (axis i) (z.fst x) ∂D.bulk := by
  obtain ⟨F,hF,hc,hs⟩ := hz
  have hl : (∫ x, A x (z.snd i x) ∂D.bulk) = ∫ x, A x (fderiv ℝ F x (axis i)) := by
    have he : (∫ x, A x (z.snd i x) ∂D.bulk) =
        ∫ x in D.carrier, A x (fderiv ℝ F x (axis i)) := by
      apply integral_congr_ae
      filter_upwards [hF.2.2 i] with x hx
      rw [hx]
    rw [he]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
    simp
  have hr : (∫ x, fderiv ℝ A x (axis i) (z.fst x) ∂D.bulk) =
      ∫ x, fderiv ℝ A x (axis i) (F x) := by
    have he : (∫ x, fderiv ℝ A x (axis i) (z.fst x) ∂D.bulk) =
        ∫ x in D.carrier, fderiv ℝ A x (axis i) (F x) := by
      apply integral_congr_ae
      filter_upwards [hF.2.1] with x hx
      rw [hx]
    rw [he]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := F) (fun h => hx (hs h)),map_zero]
  rw [hl,hr]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.id ℝ (SpatialEnd d)) (f := A) (g := F) (v := axis i)
    (compact_integrable ((ha.continuous_fderiv (by simp)).clm_apply continuous_const)
      hF.1.continuous hc)
    (compact_integrable ha.continuous
      ((hF.1.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _))
    (compact_integrable ha.continuous hF.1.continuous hc)
    (fun x _ => ha.differentiable (by simp) x) (fun x _ => hF.1.differentiable (by simp) x)

/-- The matrix test may be nonzero on the wall. -/
theorem zeroTrace_matrix_parts {z : D.Jet (Point d)}
    (hz : z ∈ closure (D.compactJets (Point d))) (ha : ContDiff ℝ ∞ A) (i : Fin d) :
    (∫ x, A x (z.snd i x) ∂D.bulk) = - ∫ x, fderiv ℝ A x (axis i) (z.fst x) ∂D.bulk := by
  have hd : Continuous (fun x => fderiv ℝ A x (axis i)) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  let L := fun z : D.Jet (Point d) => D.matrixPair ha.continuous (z.snd i)
  let R := fun z : D.Jet (Point d) => -D.matrixPair hd z.fst
  have hL : Continuous L := (D.matrixPair ha.continuous).continuous.comp
    ((PiLp.continuous_apply 2 _ i).comp (WithLp.continuous_snd _ _ _))
  have hR : Continuous R := ((D.matrixPair hd).continuous.comp (WithLp.continuous_fst _ _ _)).neg
  have he : D.compactJets (Point d) ⊆ {z | L z = R z} := by
    intro w hw
    change D.matrixPair _ _ = -D.matrixPair _ _
    rw [D.matrixPair_apply,D.matrixPair_apply]
    exact compactJets_matrix_parts hw ha i
  have hw : L z = R z := closure_minimal he (isClosed_eq hL hR) hz
  simpa only [L,R,D.matrixPair_apply] using hw

/-- Product rule moving a scalar kernel derivative to the matrix and the zero-trace jet. -/
theorem zeroTrace_matrix_kernel {z : D.Jet (Point d)}
    (hz : z ∈ closure (D.compactJets (Point d))) (ha : ContDiff ℝ ∞ A)
    {k : Point d → ℝ} (hk : ContDiff ℝ ∞ k) (i : Fin d) :
    (∫ x, fderiv ℝ k x (axis i) • A x (z.fst x) ∂D.bulk) =
      - ∫ x, k x • (A x (z.snd i x) + fderiv ℝ A x (axis i) (z.fst x)) ∂D.bulk := by
  let P := fun x => k x • A x
  let Q := fun x => k x • fderiv ℝ A x (axis i)
  let R := fun x => fderiv ℝ k x (axis i) • A x
  have hp : ContDiff ℝ ∞ P := hk.smul ha
  have hq : Continuous Q :=
    hk.continuous.smul ((ha.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hr : Continuous R :=
    ((hk.continuous_fderiv (by simp)).clm_apply continuous_const).smul ha.continuous
  have hd (x : Point d) : fderiv ℝ P x (axis i) = Q x + R x := by
    unfold P Q R
    rw [fderiv_fun_smul (hk.differentiable (by simp) x) (ha.differentiable (by simp) x),
      add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  have he := zeroTrace_matrix_parts hz hp i
  simp only [hd,add_apply] at he
  rw [integral_add (D.matrix_integrable hq _) (D.matrix_integrable hr _)] at he
  simp only [smul_add]
  change (∫ x, R x (z.fst x) ∂D.bulk) =
    - ∫ x, P x (z.snd i x) + Q x (z.fst x) ∂D.bulk
  rw [integral_add (D.matrix_integrable hp.continuous _) (D.matrix_integrable hq _),he]
  abel

end NavierStokes.Domain
