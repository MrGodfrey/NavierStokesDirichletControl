module

public import NavierStokes.Examples.Boundary
public import NavierStokes.Examples.TraceSpace
public import NavierStokes.Spaces.HDensity
public import NavierStokes.Spaces.TangentDensity
public import NavierStokes.Spaces.Partition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Nontrivial data on every prescribed wall patch

Local antisymmetric derivatives give a smooth, divergence-free field
equal to a non-tangent coordinate direction near a point of the patch.
Remove the tangential trace by a solenoidal lifting. This gives initial
states and prescribed traces genuinely outside the impermeable class,
even on an arbitrarily small patch.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Examples

open Domain

variable {d : ℕ} (D : Domain d) (i j : Fin d)

def crossField (φ : Point d → ℝ) (x : Point d) : Point d :=
  fderiv ℝ φ x (axis j) • axis i - fderiv ℝ φ x (axis i) • axis j

theorem cross_smooth {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (crossField i j φ) :=
  (hφ.fderiv_right (by simp : ∞ + 1 ≤ ∞) |>.clm_apply contDiff_const |>.smul contDiff_const).sub
    (hφ.fderiv_right (by simp : ∞ + 1 ≤ ∞) |>.clm_apply contDiff_const |>.smul contDiff_const)

theorem cross_solenoidal {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    D.SmoothSolenoidal (crossField i j φ) := by
  refine ⟨(cross_smooth i j hφ).contDiffOn, fun x _ => ?_⟩
  let f (k : Fin d) := fun y => fderiv ℝ φ y (axis k)
  let B := fderiv ℝ (fderiv ℝ φ) x
  have hf (k : Fin d) : DifferentiableAt ℝ (f k) x :=
    ((hφ.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const).differentiable (by simp) x
  have hb (k l : Fin d) : fderiv ℝ (f k) x (axis l) = B (axis l) (axis k) := by
    unfold f
    rw [fderiv_clm_apply ((hφ.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp) x)
      (differentiableAt_const (axis k))]
    simp [B]
  have he (k : Fin d) : fderiv ℝ (fun y => crossField i j φ y k) x (axis k) =
      (if i = k then B (axis k) (axis j) else 0) -
      (if j = k then B (axis k) (axis i) else 0) := by
    rw [axis_component_deriv ((cross_smooth i j hφ).differentiable (by simp) x)]
    change ⟪fderiv ℝ (f j • (fun _ => axis i) - f i • (fun _ => axis j)) x (axis k),axis k⟫ = _
    rw [fderiv_sub ((hf j).smul (differentiableAt_const _))
          ((hf i).smul (differentiableAt_const _)),
      fderiv_smul (hf j) (differentiableAt_const _), fderiv_smul (hf i) (differentiableAt_const _)]
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp [axis,EuclideanSpace.inner_single_right,hi,hj]
    · exact hb j k
    · exact hb i k
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact sub_eq_zero.mpr (hφ.contDiffAt.isSymmSndFDerivAt (by simp) _ _)

theorem cross_plateau {U : Set (Point d)} (ho : IsOpen U) {a : Point d} (ha : a ∈ U)
    (hij : i ≠ j) :
    ∃ w : Point d → Point d, ContDiff ℝ ∞ w ∧ D.SmoothSolenoidal w ∧
      (∀ x ∉ U, w x = 0) ∧ w a = axis i := by
  obtain ⟨χ,V,hχ,_,hc,_,hv,hs,hv'⟩ := smooth_plateau (isCompact_singleton (x := a)) ho
    (singleton_subset_iff.mpr ha)
  let L := EuclideanSpace.proj (𝕜 := ℝ) j
  let φ := χ * (⇑L)
  have hφ : ContDiff ℝ ∞ φ := hχ.mul L.contDiff
  refine ⟨crossField i j φ, cross_smooth i j hφ, cross_solenoidal D i j hφ, ?_, ?_⟩
  · intro x hx
    have hz : x ∉ tsupport φ := fun h => hx (hc (tsupport_mul_subset_left h))
    simp [crossField, fderiv_of_notMem_tsupport ℝ hz]
  · have he : φ =ᶠ[𝓝 a] ⇑L := by
      filter_upwards [hv.mem_nhds (hs (mem_singleton a))] with y hy
      simp [φ, hv' y hy]
    rw [crossField, he.fderiv_eq, L.fderiv]
    simp [axis,L,hij.symm]


variable {D} {Γ : Set (Point d)}

/-- Given a wall patch, we may prescribe non-impermeable data without
asking that the relative boundary of the patch be regular. -/
theorem wallStrictOn (hd : d = 2 ∨ d = 3) (hΓ : D.IsPatch Γ) :
    ∃ u ∈ D.VGamma Γ, u ∉ D.H := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨a,ha⟩ := hΓ.1
  have haw := hΓ.subset ha
  obtain ⟨U,hU,he⟩ := hΓ.2
  have haU := (show a ∈ frontier D.carrier ∩ U from he ▸ ha).2
  have hn : D.normal a ≠ 0 :=
    norm_ne_zero_iff.mp ((D.normal_unit haw).trans_ne one_ne_zero)
  have hex : ∃ k : Fin d, D.normal a k ≠ 0 := by
    by_contra! hh
    exact hn (by ext k; exact hh k)
  obtain ⟨i,hi⟩ := hex
  have hex' : ∃ j : Fin d, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp [h] at this⟩
    exact ⟨⟨0,by omega⟩,by intro e; have := congrArg Fin.val e; exact h this⟩
  obtain ⟨j,hj⟩ := hex'
  obtain ⟨w,hw,hdw,hsub,ha'⟩ := cross_plateau D i j hU haU hj
  have hm := D.continuous_mem_bulk hw.continuous
  let u := hm.toLp _
  have hu : ⇑u =ᵐ[D.bulk] w := hm.coeFn_toLp
  obtain ⟨h,ht,he'⟩ := trace_of_closed_smooth (D:=D) (u:=u) hw.contDiffOn hu.symm
  refine ⟨u, ⟨Remainder.divFree_smooth hdw hu,h,ht,?_⟩,?_⟩
  · filter_upwards [he',D.ae_boundary] with x hx hx'
    intro hxx
    rw [hx]
    exact hsub x (fun h => hxx (he.symm ▸ (show x ∈ frontier D.carrier ∩ U from ⟨hx',h⟩)))
  intro hu'
  let P := {x | ⟪w x,D.normalExtension x⟫ ≠ 0}
  have hp : IsOpen P :=
    isOpen_ne_fun (hw.continuous.inner D.normalExtension_smooth.continuous) continuous_const
  have haP : a ∈ P := by
    change ⟪w a,D.normalExtension a⟫ ≠ 0
    rw [ha',D.normalExtension_eq haw]
    simpa [axis,EuclideanSpace.inner_single_left] using hi
  have hpos := (hΓ.inter_open hp ⟨a,ha,haP⟩).surface_pos
  have hc : ⇑(D.componentWall h) =ᵐ[D.surface] 0 := by
    rw [(ht.mem_H_iff.mp hu').2]
    exact Lp.coeFn_zero ℝ 2 D.surface
  have hzero : ∀ᵐ x ∂D.surface, x ∉ Γ ∩ P := by
    filter_upwards [D.componentWall_ae h,hc,he',D.ae_boundary] with x hx hy hz hb
    rintro ⟨_,hx'⟩
    apply hx'
    rw [D.normalExtension_eq hb, ← hz, ← hx]
    exact hy
  exact hpos.ne' (by simpa [ae_iff] using hzero)

/-- The strict inclusion has a witness among the normal H¹ data.
The nonzero trace has total integral zero. -/
theorem normalStrictOn (hd : d = 2 ∨ d = 3) (hΓ : D.IsPatch Γ) :
    ∃ y ∈ D.VNormal Γ, y ∉ D.H ∧ ∃ g : D.Wall ℝ, D.HasTrace y (D.normalWall g) ∧
      g ≠ 0 ∧ D.OffPatchZero Γ g ∧ (∫ x, g x ∂D.surface) = 0 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨u,hu,hn⟩ := wallStrictOn hd hΓ
  obtain ⟨v,hv,h⟩ := D.subtract_tangent hu
  have he : u-v ∉ D.H := by
    intro h'
    exact hn (by simpa [Domain.H] using (D.solenoidal univ).add_mem h' hv)
  obtain ⟨g,hg,ho,_,hz⟩ := Domain.VNormal_flux h
  exact ⟨u-v,h,he,g,hg,fun hzero => he ((normalWall_mem_H_iff hg h.1).mpr hzero),ho,hz⟩

theorem strict_closure (hd : d = 2 ∨ d = 3) (hΓ : D.IsPatch Γ) :
    D.H ⊂ D.L2Gamma Γ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨y,hy,hny,_⟩ := normalStrictOn hd hΓ
  exact ⟨D.H_subset_L2Gamma Γ, fun h => hny (h (D.VNormal_subset_L2Gamma Γ hy))⟩

/-- For every patch we can start outside H, track any prescribed continuation
and, in a separate experiment, reach the opposite nonzero normal trace.
Both controls must be active just after time zero. -/
theorem any_patch (hd : d = 2 ∨ d = 3) (hΓ : D.IsPatch Γ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : τ < T) :
    ∃ y ∈ D.VNormal Γ, -y ∈ D.L2Gamma Γ ∧ -y ∉ D.H ∧
    ∃ a : D.Wall ℝ, a ≠ 0 ∧ D.HasTrace y (D.normalWall a) ∧
      D.HasTrace (-y) (D.normalWall (-a)) ∧
      D.OffPatchZero Γ a ∧ (∫ x, a x ∂D.surface) = 0 ∧
      (∀ v : D.Path, D.Free v 0 T →
        ∃ g u, D.NormalControlled Γ (-y) g u 0 T ∧
          (∃ r ∈ Ioc (0:ℝ) T, ∀ᵐ t ∂timeMeasure 0 r, g t ≠ 0) ∧
          ∀ t ∈ Icc τ T, u t = v t) ∧
      (∀ η : ℝ, 0 < η → ∃ g u, D.NormalControlled Γ (-y) g u 0 T ∧
        (∃ r ∈ Ioc (0:ℝ) T, ∀ᵐ t ∂timeMeasure 0 r, g t ≠ 0) ∧
        ContinuousWithinAt u (Icc 0 T) T ∧ ‖u T - y‖ < η ∧ u T - y ∈ D.V ∧
        D.SmallH1 (u T - y) η ∧ D.HasTrace (u T) (D.normalWall a)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨y,hy,_,a,ht,ha,ho,hf⟩ := normalStrictOn hd hΓ
  have hdiv : D.DivFree (-y) := (D.solenoidal D.carrier).neg_mem hy.1
  have ht' : D.HasTrace (-y) (D.normalWall (-a)) := by
    rw [map_neg]
    simpa only [neg_one_smul] using ht.smul (-1)
  have ho' : D.OffPatchZero Γ (-a) := by
    filter_upwards [ho,Lp.coeFn_neg a] with x hx he
    intro hh
    rw [he,Pi.neg_apply,hx hh,neg_zero]
  have hx := D.VNormal_subset_L2Gamma Γ (mem_VNormal_iff_scalar.mpr ⟨hdiv,-a,ht',ho'⟩)
  have hn' : -y ∉ D.H := fun h => (neg_ne_zero.mpr ha) ((normalWall_mem_H_iff ht' hdiv).mp h)
  refine ⟨y,hy,hx,hn',a,ha,ht,ht',ho,hf,?_,?_⟩
  · intro v hv
    obtain ⟨g,u,hu,hv'⟩ := (boundaryTracking d hd D Γ hΓ τ T hτ hT (-y) v hv).1 hx
    exact ⟨g,u,hu,active_control hn' (hτ.trans hT) hu,hv'⟩
  · intro η hη
    obtain ⟨g,u,hu,hc,he,hs⟩ :=
      boundaryDensity d hd D Γ hΓ T (hτ.trans hT) _ hx _ (D.VNormal_subset_L2Gamma Γ hy) η hη
    obtain ⟨hv,hs'⟩ := hs hy
    refine ⟨g,u,hu,active_control hn' (hτ.trans hT) hu,hc,he,hv,hs',?_⟩
    simpa using hv.2.zero_trace.add ht

end NavierStokes.Examples
