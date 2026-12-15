module

public import NavierStokes.Potential.Parameter
public import NavierStokes.Linear.Support
import Mathlib.Tactic.Positivity

/-! # Evaluating continuous kernels on Bochner L² data -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {X E : Type} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} [CompactSpace K]

omit [NormedAddCommGroup X] [BorelSpace X] [NormedSpace ℝ E] in
theorem L1_bound {f : X → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (μ.real univ) * ‖hf.toLp _‖ := by
  have he : (∫ x, ‖f x‖ ∂μ) = ⟪Lp.const 2 μ (1:ℝ),hf.norm.toLp _⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1:ℝ),hf.norm.coeFn_toLp] with x hx hy
    rw [hx,hy,Function.const_apply,Real.inner_apply,one_mul]
  rw [he]
  refine (real_inner_le_norm _ _).trans_eq ?_
  rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num),norm_one,one_mul,
    Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm _ hf.aestronglyMeasurable,Real.sqrt_eq_rpow]
  norm_num

def extend (k : C(K,ℝ)) (x : X) : ℝ := by
  classical
  exact if hx : x ∈ K then k ⟨x,hx⟩ else 0

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace K] in
theorem extend_eq (k : C(K,ℝ)) (x : X) (hx : x ∈ K) :
    extend k x = k ⟨x,hx⟩ := by simp [extend,hx]

omit [CompactSpace K] [MeasurableSpace X] [BorelSpace X] in
theorem extend_cont (k : C(K,ℝ)) : ContinuousOn (extend k) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (show K.domRestrict (extend k) = k from funext fun x => extend_eq k x x.property).symm ▸
    k.continuous

variable (h : ∀ᵐ x ∂μ, x ∈ K)

include h in
theorem eval_integrable (k : C(K,ℝ)) (v : Lp E 2 μ) :
    Integrable (fun x => extend k x • v x) μ := by
  have hK := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  have he : AEStronglyMeasurable (extend k) μ := by
    have hh := (extend_cont k).aestronglyMeasurable (μ := μ) hK.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem h] at hh
  refine (((Lp.memLp v).integrable (by norm_num)).norm.const_mul ‖k‖).mono'
    (he.smul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [h] with x hx
  rw [norm_smul,extend_eq k x hx]
  exact mul_le_mul_of_nonneg_right (k.norm_coe_le_norm _) (norm_nonneg _)

include h in
omit [BorelSpace X] in
theorem eval_bound (k : C(K,ℝ)) (v : Lp E 2 μ) :
    ‖∫ x, extend k x • v x ∂μ‖ ≤ Real.sqrt (μ.real univ) * ‖k‖ * ‖v‖ := by
  have hi := ((Lp.memLp v).integrable (by norm_num)).norm.const_mul ‖k‖
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [h] with x hx
    rw [norm_smul,extend_eq k x hx]
    exact mul_le_mul_of_nonneg_right (k.norm_coe_le_norm _) (norm_nonneg _)
  · rw [integral_const_mul,mul_comm _ ‖k‖,mul_assoc]
    have hl := L1_bound (Lp.memLp v)
    rw [Lp.toLp_coeFn] at hl
    exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)

def evalMap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ᵐ x ∂μ, x ∈ K) : C(K,ℝ) →L[ℝ] Lp E 2 μ →L[ℝ] E := by
  let A := fun (k : C(K,ℝ)) (v : Lp E 2 μ) => ∫ x, extend k x • v x ∂μ
  refine (LinearMap.mk₂ ℝ A ?_ ?_ ?_ ?_).mkContinuous₂ _ (eval_bound h)
  · intro k l v
    unfold A
    rw [← integral_add (eval_integrable h k v) (eval_integrable h l v)]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    simp only [extend_eq _ _ hx,ContinuousMap.add_apply,add_smul]
  · intro c k v
    unfold A
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    simp only [extend_eq _ _ hx,ContinuousMap.smul_apply,smul_assoc]
  · intro k v w
    unfold A
    rw [← integral_add (eval_integrable h k v) (eval_integrable h k w)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add v w] with x hx
    rw [hx,Pi.add_apply,smul_add]
  · intro c k v
    unfold A
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c v] with x hx
    rw [hx,Pi.smul_apply,smul_comm]

theorem evalMap_le (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ᵐ x ∂μ, x ∈ K) : ‖evalMap E h‖ ≤ Real.sqrt (μ.real univ) :=
  (evalMap E h).opNorm_le_bound₂ (Real.sqrt_nonneg _) (eval_bound h)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {φ : P → X → ℝ} [NormedSpace ℝ X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem slice_bound (hφ : ContDiff ℝ ∞ φ.uncurry) (n : ℕ) (p : P)
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun z => φ z x) p‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (Potential.slice K hφ) p‖ ≤ A := by
  refine ContinuousMultilinearMap.opNorm_le_bound hA fun v => ?_
  apply (ContinuousMap.norm_le _ (mul_nonneg hA (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro x
  let L : C(K,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have he := L.iteratedFDeriv_comp_left (x := p) (Potential.slice_smooth hφ).contDiffAt
    (i := n) (by simp)
  have hx := (iteratedFDeriv ℝ n (L ∘ Potential.slice K hφ) p).le_opNorm v
  refine (congrArg norm (congrArg (fun F : P [×n]→L[ℝ] ℝ => F v) he.symm)).trans_le
    (hx.trans (mul_le_mul_of_nonneg_right (hb x x.property) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))

theorem evalMap_eq (v : Lp E 2 μ) (hφ : ContDiff ℝ ∞ φ.uncurry) (p : P)
    (h : ∀ᵐ x ∂μ, x ∈ K) :
    evalMap E h (Potential.slice K hφ p) v = ∫ x, φ p x • v x ∂μ := by
  change (∫ x, extend (Potential.slice K hφ p) x • v x ∂μ) = _
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [extend_eq _ x hx]
  rfl

end Smoothing
end NavierStokes.Linear
