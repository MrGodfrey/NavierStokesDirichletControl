module

public import NavierStokes.Spaces.TangentialLimit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Antisymmetric derivatives with zero normal trace
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

namespace NavierStokes.Domain.TangentOperator

variable {d : ℕ} [NeZero d] {D : Domain d} (S : D.TangentOperator)

theorem parts {f φ : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (i j : Fin d) :
    (∫ x, S.part j f x * fderiv ℝ φ x (axis i) ∂D.bulk) =
      - ∫ x, S.T f x * fderiv ℝ (fderiv ℝ φ) x (axis j) (axis i) ∂D.bulk := by
  let p := fun x => fderiv ℝ φ x (axis i)
  have hp : ContDiff ℝ ∞ p := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have he := Gauss.integral_direction D (hp.mul (S.smooth hf)) (axis j)
  have hw : (∫ x, p x * S.T f x * ⟪D.normal x,axis j⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    simp [S.zero f x hx]
  rw [hw,eq_comm] at he
  have hz := (mul_eq_zero.mp he).resolve_left (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')
  have hd (x : Point d) : fderiv ℝ p x (axis j) = fderiv ℝ (fderiv ℝ φ) x (axis j) (axis i) := by
    unfold p
    rw [fderiv_clm_apply ((hφ.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp) x)
      (differentiableAt_const (axis i))]
    simp
  have hD (x : Point d) : fderiv ℝ (fun y => p y * S.T f y) x (axis j) =
      S.part j f x * p x + S.T f x * fderiv ℝ p x (axis j) := by
    rw [fderiv_fun_mul (hp.differentiable (by simp) x) ((S.smooth hf).differentiable (by simp) x)]
    simp only [part,add_apply,smul_apply,smul_eq_mul]
    rw [mul_comm (p x)]
  have hfin : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  have hi : Integrable (fun x => S.part j f x * p x) D.bulk := (D.continuous_mem_bulk
    ((S.partial_smooth j hf).continuous.mul hp.continuous)).integrable (by norm_num)
  have hj : Integrable (fun x => S.T f x * fderiv ℝ p x (axis j)) D.bulk := (D.continuous_mem_bulk ((S.smooth hf).continuous.mul
    ((hp.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis j))))).integrable
      (by norm_num)
  simp only [hD] at hz
  rw [integral_add hi hj] at hz
  simp only [hd] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem pair_mem_H {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin d)
    {u : D.Velocity}
    (hu : ⇑u =ᵐ[D.bulk] fun x => S.part j f x • axis i - S.part i f x • axis j) :
    u ∈ D.H := by
  apply (Gauss.solenoidal_iff D u univ).mpr
  intro φ hφ _ _
  have hs (x : Point d) : fderiv ℝ (fderiv ℝ φ) x (axis j) (axis i) =
      fderiv ℝ (fderiv ℝ φ) x (axis i) (axis j) :=
    hφ.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have hfin : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  have hi (i j : Fin d) : Integrable (fun x => S.part j f x * fderiv ℝ φ x (axis i)) D.bulk :=
    (D.continuous_mem_bulk ((S.partial_smooth j hf).continuous.mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))).integrable (by norm_num)
  refine (integral_congr_ae (g := fun x => S.part j f x * fderiv ℝ φ x (axis i) -
      S.part i f x * fderiv ℝ φ x (axis j)) ?_).trans ?_
  · filter_upwards [hu] with x hx
    simp only [hx,inner_sub_right,inner_gradient_left,map_smul,smul_eq_mul]
  rw [integral_sub (hi i j) (hi j i),S.parts hf hφ i j,S.parts hf hφ j i]
  simp only [hs,sub_self]

omit [NeZero d] in
theorem constant_multiplier (D : Domain d) {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∃ A : Multiplier d E F, ∀ x ∈ closure D.carrier, A.val x = L := by
  obtain ⟨χ,V,hχ,hc,_,_,_,hKV,he⟩ :=
    smooth_plateau D.compact_closure isOpen_univ (subset_univ _)
  refine ⟨⟨fun x => χ x • L,hχ.smul contDiff_const,hc.smul_right⟩,fun x hx => ?_⟩
  change χ x • L = _
  rw [he _ (hKV hx),one_smul]

include S in
theorem axis_pair {u : D.Bulk ℝ} {a : D.Wall ℝ} (ha : D.HasTrace u a) (i j : Fin d) :
    ∃ (v : D.Velocity) (b : D.Wall (Point d)), v ∈ D.H ∧ D.HasTrace v b ∧
      ⇑b =ᵐ[D.surface] fun x =>
        (D.normal x j * a x) • axis i - (D.normal x i * a x) • axis j := by
  obtain ⟨f,q,w,hf,hq⟩ := S.derivatives ha
  choose A hA using fun k : Fin d =>
    constant_multiplier D ((ContinuousLinearMap.lsmul ℝ ℝ (E := Point d)).flip (axis k))
  refine ⟨_,_,?_,((A i).hasTrace (hq j).2.1).sub ((A j).hasTrace (hq i).2.1),?_⟩
  · have hi := (((A i).act D.bulk).continuous.tendsto _).comp (hq j).1
    have hj := (((A j).act D.bulk).continuous.tendsto _).comp (hq i).1
    refine D.isClosed_H.mem_of_tendsto (hi.sub hj) (Eventually.of_forall fun n => ?_)
    apply S.pair_mem_H (hf n) i j
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [(A i).act_ae (q j n),(A j).act_ae (q i n),(hq j).2.2 n,(hq i).2.2 n,
      ae_restrict_mem D.isOpen.measurableSet] with x hi hj h₁ h₂ hx
    simp only [Function.comp_apply,Pi.sub_apply,hi,hj,hA _ x (subset_closure hx),h₁,h₂]
    rfl
  · refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [(A i).act_ae ((normalFactor D j).act D.surface a),
      (A j).act_ae ((normalFactor D i).act D.surface a),normalFactor_ae j a,
      normalFactor_ae i a,D.ae_boundary] with x hi hj h₁ h₂ hx
    simp only [Pi.sub_apply,hi,hj,hA _ x (frontier_subset_closure hx),h₁,h₂]
    rfl

end NavierStokes.Domain.TangentOperator
