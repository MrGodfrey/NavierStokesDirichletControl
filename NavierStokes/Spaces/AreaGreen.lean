module

public import NavierStokes.Spaces.AreaSurface
public import NavierStokes.Spaces.NormalLift
public import NavierStokes.Spaces.ConvectionSkew
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Green's identity from the smooth directional Gauss formula

The identity extends by continuity on the closure of the trace graph.
In particular, smooth approximants need not be divergence free.
-/

@[expose] public section

namespace NavierStokes.Domain.Gauss

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} (D : Domain d)

/-- The smooth directional formula, with the normalization of Domain.surface. -/
def DirectionLaw : Prop :=
  ∀ {f : Point d → ℝ}, ContDiff ℝ ∞ f → ∀ v : Point d,
    (∫ x, f x * ⟪D.normal x,v⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ∫ x, fderiv ℝ f x v ∂D.bulk

theorem component_integrable {μ : Measure (Point d)} {w : Point d → ℝ} (hw : MemLp w 2 μ)
    (v : Lp (Point d) 2 μ) (j : Fin d) :
    Integrable (fun x => w x * v x j) μ :=
  hw.integrable_mul ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp v)

theorem component_continuous {μ : Measure (Point d)} {w : Point d → ℝ} (hw : MemLp w 2 μ)
    (j : Fin d) : Continuous (fun v : Lp (Point d) 2 μ => ∫ x, w x * v x j ∂μ) := by
  let A : ℝ →L[ℝ] Point d := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis j)
  let u := (A.compLp (hw.toLp w))
  have he : (fun v : Lp (Point d) 2 μ => ∫ x, w x * v x j ∂μ) = fun v => ⟪u,v⟫ := by
    funext v
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.coeFn_compLp (hw.toLp w), hw.coeFn_toLp] with x hu hx
    change u x = A (hw.toLp w x) at hu
    rw [hu,hx]
    change _ = ⟪w x • axis j,v x⟫
    rw [real_inner_smul_left,axis,EuclideanSpace.inner_single_left]
    simp
  rw [he]
  exact continuous_const.inner (𝕜 := ℝ) continuous_id

theorem derivative_memLp {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    MemLp (fun x => fderiv ℝ φ x (axis i)) 2 D.bulk :=
  D.continuous_mem_bulk ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)

variable [NeZero d]

theorem normal_weight {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    MemLp (fun x => φ x * ⟪D.normal x,axis i⟫) 2 D.surface := by
  have hc : ContinuousOn (fun x => φ x * ⟪D.normal x,axis i⟫) (frontier D.carrier) :=
    hφ.continuous.continuousOn.mul (D.normal_continuousOn.inner (𝕜 := ℝ) continuousOn_const)
  obtain ⟨C,hC⟩ := D.compact_boundary.exists_bound_of_continuousOn hc
  exact MemLp.of_bound (hφ.continuous.aestronglyMeasurable.mul
    (D.normal_aestronglyMeasurable.inner aestronglyMeasurable_const)) C
    (D.ae_boundary.mono hC)

theorem coord_formula (law : DirectionLaw D) {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {u : D.Velocity} {g : D.Derivs (Point d)} {h : D.Wall (Point d)}
    (hg : D.HasGrad u g) (ht : D.HasTrace u h) (i j : Fin d) :
    (∫ x, φ x * ⟪D.normal x,axis i⟫ * h x j ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ((∫ x, φ x * (g i) x j ∂D.bulk) +
        ∫ x, fderiv ℝ φ x (axis i) * u x j ∂D.bulk) := by
  let X := D.Jet (Point d) × D.Wall (Point d)
  let L (z : X) := ∫ x, φ x * ⟪D.normal x,axis i⟫ * z.2 x j ∂D.surface
  let R (z : X) := (Area.surfaceScale d : ℝ) *
    ((∫ x, φ x * (z.1.snd i) x j ∂D.bulk) +
      ∫ x, fderiv ℝ φ x (axis i) * z.1.fst x j ∂D.bulk)
  have hl : Continuous L := (component_continuous (normal_weight D hφ i) j).comp continuous_snd
  have hφm := D.continuous_mem_bulk hφ.continuous
  have hdm := derivative_memLp D hφ i
  have hr : Continuous R := continuous_const.mul
    (((component_continuous hφm j).comp ((PiLp.continuous_apply 2 _ i).comp
      ((WithLp.continuous_snd 2 _ _).comp continuous_fst))).add
      ((component_continuous hdm j).comp ((WithLp.continuous_fst 2 _ _).comp continuous_fst)))
  suffices hh : D.traceJets (Point d) ⊆ {z | L z = R z} from
    closure_minimal hh (isClosed_eq hl hr) (ht.mem_traceClosure hg)
  rintro z ⟨f,hf,he⟩
  let a := EuclideanSpace.proj (𝕜 := ℝ) j
  have ha : ContDiff ℝ ∞ (a ∘ f) := a.contDiff.comp hf.1
  change L z = R z
  unfold L R
  rw [← integral_add (component_integrable hφm _ j) (component_integrable hdm _ j)]
  refine Eq.trans ?_ ((law (hφ.mul ha) (axis i)).trans ?_)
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

def weakDiv (g : D.Derivs (Point d)) (x : Point d) : ℝ :=
  ∑ i, (g i) x i

omit [NeZero d] in
theorem weakDiv_integrable (g : D.Derivs (Point d)) : Integrable (weakDiv D g) D.bulk := by
  have : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  exact integrable_finsetSum _ fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp (g i)).integrable (by norm_num)

omit [NeZero d] in
theorem decompose (a b : Point d) : ⟪a,b⟫ = ∑ i, ⟪a,axis i⟫ * b i := by
  rw [real_inner_comm, PiLp.inner_apply]
  simp [axis, EuclideanSpace.inner_single_right]

theorem green (law : DirectionLaw D) {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {u : D.Velocity} {g : D.Derivs (Point d)} {h : D.Wall (Point d)}
    (hg : D.HasGrad u g) (ht : D.HasTrace u h) :
    (∫ x, φ x * ⟪D.normal x,h x⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ((∫ x, φ x * weakDiv D g x ∂D.bulk) +
        ∫ x, ⟪gradient φ x,u x⟫ ∂D.bulk) := by
  have hl (x) : φ x * ⟪D.normal x,h x⟫ =
      ∑ i, φ x * ⟪D.normal x,axis i⟫ * h x i := by
    rw [decompose,Finset.mul_sum]
    simp only [mul_assoc]
  have hr (x) : ⟪gradient φ x,u x⟫ = ∑ i, fderiv ℝ φ x (axis i) * u x i := by
    rw [decompose]
    simp only [inner_gradient_left]
  simp only [hl, hr, weakDiv, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => component_integrable (normal_weight D hφ i) h i),
    integral_finsetSum _ (fun i _ => component_integrable (D.continuous_mem_bulk hφ.continuous)
      (g i) i),
    integral_finsetSum _ (fun i _ => component_integrable (derivative_memLp D hφ i) u i),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => coord_formula D law hφ hg ht i i

theorem weakDiv_zero (law : DirectionLaw D)
    {u : D.Velocity} {g : D.Derivs (Point d)} {h : D.Wall (Point d)}
    (hg : D.HasGrad u g) (ht : D.HasTrace u h) (hu : D.DivFree u) :
    weakDiv D g =ᵐ[D.bulk] 0 := by
  have he : ∀ᵐ x ∂D.bulk, x ∈ D.carrier → weakDiv D g x = 0 := by
    apply D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((weakDiv_integrable D g).integrableOn.locallyIntegrableOn)
    intro φ hφ hc hs
    have hw : (∫ x, φ x * ⟪D.normal x,h x⟫ ∂D.surface) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [D.ae_boundary] with x hx
      have hn : x ∉ tsupport φ := fun h => hx.2 (D.isOpen.interior_eq.symm ▸ hs h)
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hn) _
    rw [green D law hφ hg ht, D.divFree_test hu hφ hc hs, add_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_left (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')
  filter_upwards [he, ae_restrict_mem D.isOpen.measurableSet] with x hx hy using hx hy

theorem flux_zero (law : DirectionLaw D)
    {u : D.Velocity} {h : D.Wall (Point d)} (ht : D.HasTrace u h) (hu : D.DivFree u) :
    (∫ x, ⟪h x,D.normal x⟫ ∂D.surface) = 0 := by
  obtain ⟨g,hg,hc⟩ := ht
  have ht' : D.HasTrace u h := ⟨g,hg,hc⟩
  have he := green D law (contDiff_const (c := (1:ℝ))) hg ht'
  have hz : (∫ x, weakDiv D g x ∂D.bulk) = 0 :=
    integral_eq_zero_of_ae (weakDiv_zero D law hg ht' hu)
  simpa [hz, real_inner_comm (D.normal _) _, gradient_fun_const] using he

theorem green_divFree (law : DirectionLaw D) {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {u : D.Velocity} {h : D.Wall (Point d)} (ht : D.HasTrace u h) (hu : D.DivFree u) :
    (∫ x, φ x * ⟪D.normal x,h x⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ∫ x, ⟪gradient φ x,u x⟫ ∂D.bulk := by
  obtain ⟨g,hg,hc⟩ := ht
  have ht' : D.HasTrace u h := ⟨g,hg,hc⟩
  have hz : (∫ x, φ x * weakDiv D g x ∂D.bulk) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [weakDiv_zero D law hg ht' hu] with x hx
    exact mul_eq_zero_of_right _ hx
  rw [green D law hφ hg ht', hz, zero_add]

theorem scalar_zero (law : DirectionLaw D) {u : D.Velocity} {a : D.Wall ℝ}
    (hu : D.DivFree u) (ht : D.HasTrace u (D.normalWall a)) :
    Integrable a D.surface ∧ (∫ x, a x ∂D.surface) = 0 := by
  refine ⟨(Lp.memLp a).integrable (by norm_num), Eq.trans (integral_congr_ae ?_)
    (flux_zero D law ht hu)⟩
  filter_upwards [D.normalWall_ae a, D.ae_boundary] with x hx hw
  rw [hx,real_inner_smul_left,real_inner_self_eq_norm_sq,D.normal_unit hw,one_pow,mul_one]

theorem normal_zero (law : DirectionLaw D) {u : D.Velocity} {Γ : Set (Point d)}
    (hu : u ∈ D.VNormal Γ) :
    ∃ a : D.Wall ℝ, D.HasTrace u (D.normalWall a) ∧ D.OffPatchZero Γ a ∧
      Integrable a D.surface ∧ (∫ x, a x ∂D.surface) = 0 := by
  obtain ⟨hd,a,ht,ho⟩ := mem_VNormal_iff_scalar.mp hu
  exact ⟨a,ht,ho,scalar_zero D law hd ht⟩

theorem path_zero (law : DirectionLaw D) {u : D.Path} {g : ℝ → D.Wall ℝ} {a b : ℝ}
    (hu : ∀ᵐ t ∂timeMeasure a b, D.DivFree (u t))
    (ht : ∀ᵐ t ∂timeMeasure a b, ∃ h : D.Wall (Point d),
      D.HasTrace (u t) h ∧ ∀ᵐ y ∂D.surface, h y = g t y • D.normal y) :
    ∀ᵐ t ∂timeMeasure a b, Integrable (g t) D.surface ∧ (∫ y, g t y ∂D.surface) = 0 := by
  filter_upwards [hu,ht] with t hd ht'
  obtain ⟨h,hh,he⟩ := ht'
  have hz : D.normalWall (g t) = h := Lp.ext ((D.normalWall_ae _).trans (Filter.EventuallyEq.symm he))
  exact scalar_zero D law hd (hz.symm ▸ hh)

end
end NavierStokes.Domain.Gauss
