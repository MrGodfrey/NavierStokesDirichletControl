module

public import NavierStokes.Stress.JetMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localized traces with vanishing normal moment and nonzero wall gradient -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)

theorem normal_positive {v : Point d} (hv : v ≠ 0) :
    ∃ x ∈ frontier D.carrier, 0 < ⟪D.normal x,v⟫ := by
  obtain ⟨C,hC⟩ := D.compact_boundary.exists_bound_of_continuousOn
    ((continuous_id.inner (𝕜 := ℝ) (continuous_const (y := v))).continuousOn)
  let f := fun x : Point d => ⟪x,v⟫ + C
  have hf : ContDiff ℝ ∞ f := (contDiff_id.inner ℝ contDiff_const).add contDiff_const
  have hd (x : Point d) : fderiv ℝ f x v = ‖v‖^2 := by
    rw [show f = (fun x : Point d => ⟪id x,(fun _ => v) x⟫) + (fun _ => C) from rfl,
      fderiv_add (differentiableAt_id.inner ℝ (differentiableAt_const _)) (differentiableAt_const _),
      add_apply,fderiv_inner_apply ℝ differentiableAt_id (differentiableAt_const _)]
    simp
  have hp : 0 < ∫ x, f x * ⟪D.normal x,v⟫ ∂D.surface := by
    rw [Gauss.integral_direction D hf v]
    simp_rw [hd]
    rw [integral_const,smul_eq_mul,bulk,Measure.real,Measure.restrict_apply_univ]
    exact mul_pos (NNReal.coe_pos.mpr (Area.surfaceScale_pos d))
      (mul_pos D.volume_real_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)))
  by_contra! h
  apply hp.not_ge
  apply integral_nonpos_of_ae
  filter_upwards [D.ae_boundary] with x hx
  apply mul_nonpos_of_nonneg_of_nonpos _ (h x hx)
  have hb : |⟪x,v⟫| ≤ C := hC x hx
  exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans hb)

theorem normal_bump {v x : Point d} (hx : x ∈ frontier D.carrier)
    (hv : 0 < ⟪D.normal x,v⟫) :
    ∃ χ : Point d → ℝ, ContDiff ℝ ∞ χ ∧ (χ =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ y ∈ frontier D.carrier, y ∈ tsupport χ → 0 < ⟪D.normal y,v⟫) ∧
      0 < D.normalConstraint 1 v (D.wallJets 1 χ) := by
  let U := {y | 0 < ⟪D.normalExtension y,v⟫}
  have ho : IsOpen U := isOpen_lt continuous_const
    (D.normalExtension_smooth.continuous.inner continuous_const)
  have hu : x ∈ U := by simpa [U,D.normalExtension_eq hx] using hv
  obtain ⟨χ,W,hχ,_,hs,hr,hw,hxw,h1⟩ :=
    smooth_plateau isCompact_singleton ho (singleton_subset_iff.mpr hu)
  have he : χ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hw.mem_nhds (hxw (mem_singleton _))] with y hy using h1 y hy
  have hn (y) (hy : y ∈ frontier D.carrier) (ht : y ∈ tsupport χ) :
      0 < ⟪D.normal y,v⟫ := by simpa [U,D.normalExtension_eq hy] using hs ht
  refine ⟨χ,hχ,he,hn,?_⟩
  rw [D.normalConstraint_apply _ _ hχ.contDiffOn,← D.jetArea_integral]
  have hc := (hχ.continuous.comp (continuous_subtype_val (p := fun y => y ∈ frontier D.carrier))).mul
    (D.normal_continuousOn.domRestrict.inner (𝕜 := ℝ) (continuous_const (y := v)))
  have : CompactSpace (frontier D.carrier) := isCompact_iff_compactSpace.mp D.compact_boundary
  refine integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
    (x := ⟨x,hx⟩) (mul_ne_zero (by simp [he.eq_of_nhds]) hv.ne')
  intro y
  by_cases hy : y.val ∈ tsupport χ
  · exact mul_nonneg (hr _).1 (hn _ y.property hy).le
  simp [image_eq_zero_of_notMem_tsupport hy]

theorem positive_jetMoment {v : Point d} {u : D.WallJetSpace 1}
    (h : ∀ x : frontier D.carrier, D.jetGradient u x ≠ 0 → 0 < ⟪D.normal x.val,v⟫)
    {x : frontier D.carrier} (hx : D.jetGradient u x ≠ 0) : 0 < D.jetMoment v u := by
  have hc := (D.normal_continuousOn.domRestrict.inner (𝕜 := ℝ) (continuous_const (y := v))).mul
    ((D.jetGradient u).continuous.norm.pow 2)
  have : CompactSpace (frontier D.carrier) := isCompact_iff_compactSpace.mp D.compact_boundary
  refine integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
    (x := x) (mul_ne_zero (h _ hx).ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  intro y
  by_cases hy : D.jetGradient u y = 0
  · simp [hy]
  exact mul_nonneg (h _ hy).le (sq_nonneg _)

end NavierStokes.Domain
