module

public import NavierStokes.Spaces.AreaFlux
public import NavierStokes.Spaces.Density

/-! # Directional integration by parts for Hilbert-valued functions of zero trace -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

namespace ZeroBoundary

theorem pair_integrable {μ : Measure (Point d)} {w : Point d → ℝ} (hw : MemLp w 2 μ)
    (v : Lp E 2 μ) (e : E) :
    Integrable (fun x => w x * ⟪e,v x⟫) μ :=
  hw.integrable_mul ((innerSL ℝ e).comp_memLp v)

theorem pair_continuous {μ : Measure (Point d)} {w : Point d → ℝ} (hw : MemLp w 2 μ)
    (e : E) : Continuous (fun v : Lp E 2 μ => ∫ x, w x * ⟪e,v x⟫ ∂μ) := by
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let u := A.compLp (hw.toLp w)
  have he : (fun v : Lp E 2 μ => ∫ x, w x * ⟪e,v x⟫ ∂μ) = fun v => ⟪u,v⟫ := by
    funext v
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.coeFn_compLp (hw.toLp w), hw.coeFn_toLp] with x hu hx
    change u x = A (hw.toLp w x) at hu
    rw [hu,hx]
    exact (real_inner_smul_left e (v x) (w x)).symm
  rw [he]
  exact continuous_const.inner (𝕜 := ℝ) continuous_id

variable [CompleteSpace E]

theorem pair_formula [NeZero d] (e : E) {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {u : D.Bulk E} {g : D.Derivs E} {h : D.Wall E}
    (hg : D.HasGrad u g) (ht : D.HasTrace u h) (i : Fin d) :
    (∫ x, φ x * ⟪D.normal x,axis i⟫ * ⟪e,h x⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ((∫ x, φ x * ⟪e,(g i) x⟫ ∂D.bulk) +
        ∫ x, fderiv ℝ φ x (axis i) * ⟪e,u x⟫ ∂D.bulk) := by
  let X := D.Jet E × D.Wall E
  let L (z : X) := ∫ x, φ x * ⟪D.normal x,axis i⟫ * ⟪e,z.2 x⟫ ∂D.surface
  let R (z : X) := (Area.surfaceScale d : ℝ) *
    ((∫ x, φ x * ⟪e,(z.1.snd i) x⟫ ∂D.bulk) +
      ∫ x, fderiv ℝ φ x (axis i) * ⟪e,z.1.fst x⟫ ∂D.bulk)
  have hl : Continuous L := (pair_continuous (Gauss.normal_weight D hφ i) e).comp continuous_snd
  have hφm := D.continuous_mem_bulk hφ.continuous
  have hdm := Gauss.derivative_memLp D hφ i
  have hr : Continuous R := continuous_const.mul
    (((pair_continuous hφm e).comp ((PiLp.continuous_apply 2 _ i).comp
      ((WithLp.continuous_snd 2 _ _).comp continuous_fst))).add
      ((pair_continuous hdm e).comp ((WithLp.continuous_fst 2 _ _).comp continuous_fst)))
  suffices hh : D.traceJets E ⊆ {z | L z = R z} from
    closure_minimal hh (isClosed_eq hl hr) (ht.mem_traceClosure hg)
  rintro z ⟨f,hf,he⟩
  let a : E →L[ℝ] ℝ := innerSL ℝ e
  have ha : ContDiff ℝ ∞ (a ∘ f) := a.contDiff.comp hf.1
  change L z = R z
  unfold L R
  rw [← integral_add (pair_integrable hφm _ e) (pair_integrable hdm _ e)]
  refine Eq.trans ?_ ((D.directionLaw (hφ.mul ha) (axis i)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, mul_right_comm]
    rfl
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.2.1,hf.2.2 i] with x hx hy
  rw [hx,hy,fderiv_fun_mul (hφ.differentiable (by simp) x) (ha.differentiable (by simp) x),
    fderiv_comp x a.differentiableAt (hf.1.differentiable (by simp) x), a.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, Function.comp_apply]
  rw [mul_comm (a (f x))]
  rfl


omit [CompleteSpace E] in
theorem smul_integrable {w : Point d → ℝ} (hw : MemLp w 2 D.bulk) (v : D.Bulk E) :
    Integrable (fun x => w x • v x) D.bulk := by
  apply Integrable.mono' (hw.norm.integrable_mul (Lp.memLp v).norm)
    (hw.aestronglyMeasurable.smul (Lp.memLp v).aestronglyMeasurable)
  exact Eventually.of_forall fun x => (norm_smul _ _).le

omit [CompleteSpace E] in
theorem zeroExtension_integral (w : Point d → ℝ) (v : D.Bulk E) :
    (∫ x, w x • D.zeroExtend v x) = ∫ x, w x • v x ∂D.bulk := by
  change _ = ∫ x in D.carrier, w x • v x
  rw [← integral_indicator D.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [D.zeroExtend_ae v] with x hx
  rw [hx]
  by_cases hxD : x ∈ D.carrier
  · rw [indicator_of_mem hxD,indicator_of_mem hxD]
  · rw [indicator_of_notMem hxD,indicator_of_notMem hxD,smul_zero]

theorem parts [NeZero d] {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {u : D.Bulk E} {g : D.Derivs E} (hg : D.HasGrad u g) (ht : D.HasTrace u 0) (i : Fin d) :
    (∫ x, φ x • D.zeroExtend (g i) x) =
      -(∫ x, fderiv ℝ φ x (axis i) • D.zeroExtend u x) := by
  rw [zeroExtension_integral,zeroExtension_integral]
  apply ext_inner_left ℝ
  intro e
  rw [inner_neg_right, ← integral_inner (smul_integrable (D.continuous_mem_bulk hφ.continuous) _),
    ← integral_inner (smul_integrable (Gauss.derivative_memLp D hφ i) _)]
  simp only [real_inner_smul_right]
  have h := pair_formula e hφ hg ht i
  have hz : (∫ x, φ x * ⟪D.normal x,axis i⟫ * ⟪e,(0 : D.Wall E) x⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero E 2 D.surface] with x hx
    change (0 : D.Wall E) x = 0 at hx
    rw [hx,inner_zero_right,mul_zero]
    rfl
  rw [hz] at h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h.symm).resolve_left
    (by exact_mod_cast (Area.surfaceScale_pos d).ne'))

theorem mollify_gradient [NeZero d] (k : Kernel d) {u : D.Bulk E} {g : D.Derivs E}
    (hg : D.HasGrad u g) (ht : D.HasTrace u 0) (x : Point d) (i : Fin d) :
    fderiv ℝ (k.mollify (D.zeroExtend u)) x (axis i) = k.mollify (D.zeroExtend (g i)) x := by
  have he : k.mollify (D.zeroExtend (g i)) x =
      ∫ y, k.weight (x-y) • D.zeroExtend (g i) y := rfl
  rw [k.mollify_fderiv, he, parts (φ := fun y => k.weight (x-y)) (k.smooth.comp (contDiff_const.sub contDiff_id)) hg ht i,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  change _ = -(fderiv ℝ (fun w => k.weight (x-w)) y (axis i) • D.zeroExtend u y)
  rw [fderiv_fun_comp _ (k.smooth.differentiable (by simp) (x-y))
    (differentiableAt_id.const_sub x), ContinuousLinearMap.comp_apply,
    fderiv_const_sub, fderiv_fun_id, neg_apply, ContinuousLinearMap.id_apply,
    map_neg, neg_smul, neg_neg]

end ZeroBoundary
end NavierStokes.Domain
