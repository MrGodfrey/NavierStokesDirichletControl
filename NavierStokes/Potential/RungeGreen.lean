module

public import NavierStokes.Potential.RungeLaplace
public import NavierStokes.Stokes.PressureGradient
public import NavierStokes.Spaces.Ball
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Ring

/-! # Local Gauss formula for the closed-domain representatives -/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped Distributions ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {K V : Set (Point d)}

theorem integrable_on_support {μ : Measure (Point d)} [IsFiniteMeasure μ]
    (hc : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) {w : Point d → ℝ} (hw : ContinuousOn w K) :
    Integrable w μ := by
  have hi : IntegrableOn w K μ := hw.integrableOn_compact hc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi

theorem integral_tendsto_on_patch {μ : Measure (Point d)} [IsFiniteMeasure μ]
    (hc : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K)
    {A : ℕ → Point d → ℝ} {F w : Point d → ℝ}
    (hA : ∀ n, Continuous (A n)) (hF : ContinuousOn F K)
    (ht : TendstoUniformlyOn A F atTop (K ∩ V))
    (hw : ContinuousOn w K) (hs : ∀ x ∉ V, w x = 0) :
    Tendsto (fun n => ∫ x, w x * A n x ∂μ) atTop (𝓝 (∫ x, w x * F x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖w x‖ * (‖F x‖ + 1))
  · exact Eventually.of_forall fun n =>
      (integrable_on_support hc hm (hw.mul (hA n).continuousOn)).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with n hn
    filter_upwards [hm] with x hx
    by_cases hxV : x ∈ V
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply sub_le_iff_le_add'.mp
      have hb := hn x ⟨hx,hxV⟩
      rw [dist_comm, dist_eq_norm] at hb
      exact (norm_sub_norm_le _ _).trans hb.le
    · simp [hs x hxV]
  · exact integrable_on_support hc hm (hw.norm.mul (hF.norm.add continuousOn_const))
  · filter_upwards [hm] with x hx
    by_cases hxV : x ∈ V
    · exact tendsto_const_nhds.mul (ht.tendsto_at ⟨hx,hxV⟩)
    · simp [hs x hxV]

variable [NeZero d] {g : List (Fin d) → D.Bulk ℝ}

theorem GradTower.gauss_patch (hg : D.GradTower g) {x : Point d} (hx : x ∈ closure D.carrier) :
    ∃ V : Set (Point d), IsOpen V ∧ x ∈ V ∧
      ∀ φ : Point d → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ V →
      ∀ l : List (Fin d), ∀ i : Fin d,
      (∫ y, φ y * ⟪D.normal y,axis i⟫ * D.highRep (g l) y ∂D.surface) =
        (Area.surfaceScale d : ℝ) * ((∫ y, φ y * D.highRep (g (i::l)) y ∂D.bulk) +
          ∫ y, fderiv ℝ φ y (axis i) * D.highRep (g l) y ∂D.bulk) := by
  obtain ⟨V,_,ho,hxV,h⟩ := high_patch hx
  obtain ⟨A,hA,hf⟩ := h g hg
  refine ⟨V,ho,hxV,?_⟩
  intro φ hφ hs l i
  have hm : ∀ᵐ y ∂D.bulk, y ∈ closure D.carrier :=
    (ae_restrict_mem D.isOpen.measurableSet).mono fun _ hy => subset_closure hy
  have hz (y) (hy : y ∉ V) : φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
  have hN : ContinuousOn (fun y => φ y * ⟪D.normal y,axis i⟫) (frontier D.carrier) :=
    hφ.continuous.continuousOn.mul (D.normal_continuousOn.inner (𝕜 := ℝ) continuousOn_const)
  have h₁ := integral_tendsto_on_patch D.compact_boundary D.ae_boundary
    (fun n => ((hA n).smooth l).continuous) ((hg.highRep_continuousOn l).mono frontier_subset_closure)
    ((hf l).1.mono
      (inter_subset_inter frontier_subset_closure (Subset.refl V))) hN
    (fun y hy => by rw [hz y hy, zero_mul])
  have h₂ := integral_tendsto_on_patch D.compact_closure hm
    (fun n => ((hA n).smooth (i::l)).continuous) (hg.highRep_continuousOn (i::l))
    (hf (i::l)).1 hφ.continuous.continuousOn hz
  have hd : Continuous (fun y => fderiv ℝ φ y (axis i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₃ := integral_tendsto_on_patch D.compact_closure hm
    (fun n => ((hA n).smooth l).continuous) (hg.highRep_continuousOn l)
    (hf l).1 hd.continuousOn
    (fun y hy => by rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (hs h))]; rfl)
  apply tendsto_nhds_unique h₁
  refine (tendsto_const_nhds.mul (h₂.add h₃)).congr' (Eventually.of_forall fun n => ?_)
  have he := Gauss.integral_direction D (hφ.mul ((hA n).smooth l)) (axis i)
  rw [← integral_add (f := fun x => φ x * A n (i::l) x)
    (g := fun x => fderiv ℝ φ x (axis i) * A n l x) (integrable_on_support D.compact_closure hm
    (hφ.continuous.mul ((hA n).smooth (i::l)).continuous).continuousOn)
    (integrable_on_support D.compact_closure hm (hd.mul ((hA n).smooth l).continuous).continuousOn)]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
    rw [fderiv_fun_mul (hφ.differentiable (by simp) y)
      (((hA n).smooth l).differentiable (by simp) y), add_apply, smul_apply, smul_apply]
    simp only [smul_eq_mul]
    by_cases hyV : y ∈ V
    · rw [(hA n).grad l y ⟨hy,hyV⟩ i, mul_comm (A n l y)]
    · rw [hz y hyV,zero_mul,zero_mul,mul_comm (A n l y)]
  · apply integral_congr_ae
    exact ae_of_all _ fun y => by ring

end NavierStokes.Domain
