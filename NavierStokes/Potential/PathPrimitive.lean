module

public import NavierStokes.Potential.PathMap
public import NavierStokes.Linear.Volterra

/-! Bounded primitive on continuous paths and a Volterra inverse. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace NavierStokes.Potential

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def extendPath (u : UnitPath E) (t : ℝ) := u (projIcc 0 1 zero_le_one t)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem extendPath_cont (u : UnitPath E) : Continuous (extendPath u) :=
  u.continuous.comp continuous_projIcc

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem extendPath_eq (u : UnitPath E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    extendPath u t = u ⟨t,ht⟩ := by
  unfold extendPath
  rw [projIcc_of_mem _ ht]

def pathPrimitive : UnitPath E →L[ℝ] UnitPath E := by
  let I (u : UnitPath E) := fun t : ℝ => ∫ t' in 0..t, extendPath u t'
  have hI u : Continuous (I u) := by
    have hc := extendPath_cont u
    exact continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt
  let F : UnitPath E →ₗ[ℝ] UnitPath E :=
    { toFun := fun u => ⟨_,(hI u).comp continuous_subtype_val⟩
      map_add' := fun u v => ContinuousMap.ext fun t =>
        intervalIntegral.integral_add ((extendPath_cont u).intervalIntegrable 0 t)
          ((extendPath_cont v).intervalIntegrable 0 t)
      map_smul' := fun c u => ContinuousMap.ext fun t =>
        intervalIntegral.integral_smul c (extendPath u) }
  refine LinearMap.mkContinuous (E := UnitPath E) (F := UnitPath E)
    (σ := RingHom.id ℝ) F 1 ?_
  intro u
  rw [one_mul]
  apply ((F u).norm_le (norm_nonneg u)).mpr
  intro t
  have h : ∀ r ∈ uIoc (0:ℝ) t.val, ‖extendPath u r‖ ≤ ‖u‖ := fun _ _ => u.norm_coe_le_norm _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans ?_
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.property.2

theorem pathPrimitive_apply (u : UnitPath E) (t : Icc (0:ℝ) 1) :
    pathPrimitive u t = ∫ s in 0..t.val, extendPath u s := rfl

theorem pathPrimitive_square (u : UnitPath E) (t : Icc (0:ℝ) 1) :
    ‖pathPrimitive u t‖^2 ≤ ∫ s in 0..t.val, ‖extendPath u s‖^2 := by
  let N := ‖pathPrimitive u t‖
  have hn : 0 ≤ N := norm_nonneg _
  have hc := (extendPath_cont u).norm
  have he := intervalIntegral.integral_mono_on (f := fun s => (2*N) * ‖extendPath u s‖)
    (g := fun s => ‖extendPath u s‖^2 + N^2) t.property.1
    ((continuous_const.mul hc).intervalIntegrable (μ := volume) _ _)
    (((hc.pow 2).add continuous_const).intervalIntegrable _ _)
    (fun s _ => by nlinarith [sq_nonneg (‖extendPath u s‖ - N)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f := fun s => ‖extendPath u s‖^2) (g := fun _ => N^2)
    ((hc.pow 2).intervalIntegrable _ _) (intervalIntegrable_const),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at he
  have hN : N ≤ ∫ s in 0..t.val, ‖extendPath u s‖ :=
    intervalIntegral.norm_integral_le_integral_norm t.property.1
  change N^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hN hn,
    mul_le_mul_of_nonneg_right t.property.2 (sq_nonneg N)]

theorem path_volterra (A : UnitPath (E →L[ℝ] E)) (w : UnitPath E) :
    Linear.Volterra E ‖A‖ (fun u => w + pathPrimitive (pathMul A u)) := by
  intro u v
  let g := pathMul A (u - v)
  refine ⟨extendPath g,?_,?_,?_⟩
  · exact MemLp.of_bound (extendPath_cont g).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun t => g.norm_coe_le_norm _)
  · intro r hr
    rw [extendPath_eq g hr,dist_eq_norm]
    exact ((A ⟨r,hr⟩).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm _) (norm_nonneg _))
  · intro t
    simp only [ContinuousMap.add_apply,add_sub_add_left_eq_sub]
    simpa only [g,map_sub,ContinuousMap.sub_apply] using pathPrimitive_square g t

def pathLinear (A : UnitPath (E →L[ℝ] E)) : UnitPath E →L[ℝ] UnitPath E :=
  ContinuousLinearMap.id ℝ _ - pathPrimitive ∘L pathMul A

theorem pathLinear_invertible (A : UnitPath (E →L[ℝ] E)) : (pathLinear A).IsInvertible := by
  have h : Function.Bijective (pathLinear A) := by
    rw [Function.bijective_iff_existsUnique]
    intro w
    have he (u : UnitPath E) : pathLinear A u = w ↔ w + pathPrimitive (pathMul A u) = u := by
      change u - pathPrimitive (pathMul A u) = w ↔ _
      rw [sub_eq_iff_eq_add,eq_comm]
    simp_rw [he]
    exact (path_volterra A w).existsUnique (norm_nonneg A)
  exact ⟨ContinuousLinearEquiv.ofBijective (pathLinear A)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2),rfl⟩

end NavierStokes.Potential
