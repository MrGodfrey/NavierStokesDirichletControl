import NavierStokes.Examples.FreeReference
import NavierStokes.Examples.LocalTrace
import NavierStokes.Examples.Patch
import NavierStokes.Theorems.BoundaryTracking
import NavierStokes.Theorems.BoundaryDensity
import NavierStokes.Spaces.LinearTrace
import NavierStokes.Theorems.InteriorTracking
import NavierStokes.Theorems.InteriorDensity
import NavierStokes.Spaces.Ball
open NavierStokes Set MeasureTheory
open scoped ContDiff

/-! Unfold the targets independently of their abbreviations.
The unit ball instances check that the two dimensional cases can be instantiated. -/

example : ∀ d : ℕ, (d = 2 ∨ d = 3) → ∀ D : Domain d, ∀ e : Point d, ‖e‖ = 1 →
    ∀ Q : Set (Point d), Q.Nonempty ∧ IsOpen Q ∧ Q ⊆ D.carrier →
    ∀ T : ℝ, 0 < T → ∀ x ∈ D.H, ∀ y ∈ D.H, ∀ η : ℝ, 0 < η →
    ∃ (ζ : ℝ × Point d → ℝ) (u : ℝ → D.Velocity),
      (ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ioo 0 T ×ˢ Q) ∧
      D.LerayHopf x (fun p => ζ p • e) u 0 T ∧ ‖u T - y‖ < η ∧
      (y ∈ D.V → ∃ g, D.HasGrad (u T-y) g ∧ ‖WithLp.toLp 2 (u T-y,g)‖ < η) :=
  NavierStokes.interiorDensity

example (d : ℕ) (hd : d = 2 ∨ d = 3) :
    let D := Domain.unitBall d
    let e := axis (⟨0,by omega⟩ : Fin d)
    ∃ (ζ : SpaceTime d → ℝ) (u : D.Path), InteriorControl D.carrier 0 1 ζ ∧
      D.LerayHopf 0 (scalarForce e ζ) u 0 1 ∧ ‖u 1‖ < 1 ∧ D.SmallH1 (u 1) 1 := by
  intro D e
  have he : ‖e‖ = 1 := by simp [e,axis,EuclideanSpace.single,PiLp.norm_single]
  have hQ : D.IsInteriorControl D.carrier := ⟨D.connected.nonempty,D.isOpen,Subset.rfl⟩
  obtain ⟨ζ,u,hζ,hu,hl,hh⟩ := NavierStokes.interiorDensity d hd D e he D.carrier hQ 1
    zero_lt_one 0 D.zero_mem_V.1 0 D.zero_mem_V.1 1 zero_lt_one
  exact ⟨ζ,u,hζ,hu,by simpa using hl,by simpa using hh D.zero_mem_V⟩

/- Each given reference path, all times including the tracking time itself. -/
example : ∀ d : ℕ, (d = 2 ∨ d = 3) → ∀ D : Domain d, ∀ e : Point d, ‖e‖ = 1 →
    ∀ Q : Set (Point d), Q.Nonempty ∧ IsOpen Q ∧ Q ⊆ D.carrier →
    ∀ τ T : ℝ, 0 < τ → τ < T → ∀ x ∈ D.H, ∀ v : ℝ → D.Velocity, D.Free v 0 T →
    ∃ (ζ : ℝ × Point d → ℝ) (u : ℝ → D.Velocity),
      (ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ioo 0 τ ×ˢ Q) ∧
      D.LerayHopf x (fun p => ζ p • e) u 0 T ∧ ∀ t, τ ≤ t ∧ t ≤ T → u t = v t :=
  NavierStokes.interiorTracking

/- Include the whole closure and every requested subpatch. Exhibit the smooth
ambient representative and the support relative to the space-time boundary. -/
example : ∀ d : ℕ, (d = 2 ∨ d = 3) → ∀ D : Domain d, ∀ Γ : Set (Point d),
    (Γ.Nonempty ∧ ∃ U : Set (Point d), IsOpen U ∧ Γ = frontier D.carrier ∩ U) →
    ∀ τ T : ℝ, 0 < τ → τ < T → ∀ x : D.Velocity, ∀ v : ℝ → D.Velocity,
    D.LerayHopf (v 0) 0 v 0 T →
    (x ∈ closure (D.VGamma Γ) →
      ∃ (g : ℝ → D.Wall ℝ) (u : ℝ → D.Velocity), D.NormalControlled Γ x g u 0 T ∧
        ∀ t, τ ≤ t ∧ t ≤ T → u t = v t) ∧
    (x ∈ D.H → ∀ Γ₀ : Set (Point d), D.IsPatch Γ₀ → Γ₀ ⊆ Γ →
      ∃ (g : ℝ → D.Wall ℝ) (u : ℝ → D.Velocity), D.NormalControlled Γ x g u 0 T ∧
        (∃ w : ℝ × Point d → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
          closure {z | z.2 ∈ frontier D.carrier ∧ w z ≠ 0} ⊆ Ioo 0 τ ×ˢ Γ₀ ∧
            ∀ t, ⇑(g t) =ᵐ[D.surface] fun y => w (t,y)) ∧
        ∀ t, τ ≤ t ∧ t ≤ T → u t = v t) :=
  NavierStokes.boundaryTracking

/- In addition to the zero-trace difference, verify equality of traces
as classes on the surface, for every admissible terminal trace. -/
example : ∀ d : ℕ, (d = 2 ∨ d = 3) → ∀ D : Domain d, ∀ Γ : Set (Point d),
    D.IsPatch Γ → ∀ T : ℝ, 0 < T → ∀ x ∈ closure (D.VGamma Γ),
    ∀ y ∈ closure (D.VGamma Γ), ∀ η : ℝ, 0 < η →
    ∃ (g : ℝ → D.Wall ℝ) (u : ℝ → D.Velocity), D.NormalControlled Γ x g u 0 T ∧
      ContinuousWithinAt u (Icc 0 T) T ∧ ‖u T - y‖ < η ∧
      (y ∈ D.VNormal Γ → u T - y ∈ D.V ∧
        (∃ h, D.HasGrad (u T-y) h ∧ ‖WithLp.toLp 2 (u T-y,h)‖ < η) ∧
        ∀ h, D.HasTrace y h → D.HasTrace (u T) h) := by
  intro d hd D Γ hΓ T hT x hx y hy η hη
  obtain ⟨g,u,hu,hc,herr,hmore⟩ :=
    NavierStokes.boundaryDensity d hd D Γ hΓ T hT x hx y hy η hη
  refine ⟨g,u,hu,hc,herr,fun h => ⟨(hmore h).1,(hmore h).2,?_⟩⟩
  intro w hw
  simpa using (hmore h).1.2.zero_trace.add hw

/- The following tests use proper control regions and nonzero data in each
physical dimension. The direction e remains arbitrary. -/
open NavierStokes.Domain NavierStokes.Examples Metric

example (d : ℕ) (hd : d = 2 ∨ d = 3) (e : Point d) (he : ‖e‖ = 1)
    (T η : ℝ) (hT : 0 < T) (hη : 0 < η) :
    let D := unitBall d
    let y := vortexVelocity (⟨0,by omega⟩ : Fin d) ⟨1,by omega⟩
    y ∈ D.V ∧ y ≠ 0 ∧ ∃ (ζ : SpaceTime d → ℝ) (u : D.Path),
      InteriorControl (ball 0 (1/2)) 0 T ζ ∧ ζ ≠ 0 ∧
      D.LerayHopf 0 (scalarForce e ζ) u 0 T ∧ u T ≠ 0 ∧
      ‖u T-y‖ < η ∧ D.SmallH1 (u T-y) η := by
  intro D y
  exact vortex_density (i := (⟨0, by omega⟩ : Fin d)) (j := ⟨1,by omega⟩)
    (by intro h; have := congrArg Fin.val h; simp at this) hd he
    (interior_ball (by norm_num) (by norm_num)) hT hη

example (d : ℕ) (hd : d = 2 ∨ d = 3) (τ T : ℝ) (hτ : 0 < τ) (hT : τ < T) :
    let D := unitBall d
    let i : Fin d := ⟨0,by omega⟩
    let x := swirlVelocity i ⟨1,by omega⟩
    let P := hemisphere (axis i)
    x ∈ D.H ∧ x ≠ 0 ∧ P ⊂ frontier D.carrier ∧
      ∃ g u, D.NormalControlled (frontier D.carrier) x g u 0 T ∧
        D.SmoothBoundaryControl P 0 τ g ∧
        (∀ t, D.OffPatchZero P (g t) ∧ (∫ y, g t y ∂D.surface) = 0) ∧
        (∀ t ∉ Ioo 0 τ, g t = 0) ∧ ∀ t ∈ Icc τ T, u t = 0 := by
  intro D i x P
  exact hemisphere_tracking (i := i) (j := ⟨1,by omega⟩)
    (by intro h; have := congrArg Fin.val h; simp [i] at this) hd (axis_norm i)
    hτ hT 0 (D.free_zero 0 T)

/- The weak normal trace is an element of the dual of the trace Hilbert
space. The scalar boundary function is itself square integrable in that
space. Compare these formulations even on a patch with an irregular edge. -/
open NavierStokes.Review

example (d : ℕ) [NeZero d] (hd : d = 2 ∨ d = 3) (D : Domain d)
    (Γ : Set (Point d)) (hΓ : D.IsPatch Γ)
    (τ T : ℝ) (hτ : 0 < τ) (hT : τ < T) :
    ∃ x ∈ closure (D.VGamma Γ), D.DivFree x ∧ normalDual D x ≠ 0 ∧
      ∀ v : ℝ → D.Velocity, D.Free v 0 T →
      ∃ (g : ℝ → D.Wall ℝ) (u : D.Path) (q : ℝ → Half D),
        D.NormalControlled Γ x g u 0 T ∧
        MemLp q 2 (timeMeasure 0 T) ∧ (fun t => onWall D (q t)) =ᵐ[timeMeasure 0 T] g ∧
        (∃ r ∈ Ioc (0:ℝ) T, ∀ᵐ t ∂timeMeasure 0 r, g t ≠ 0 ∧ q t ≠ 0) ∧
        ∀ t ∈ Icc τ T, u t = v t := by
  obtain ⟨y,hy,hn,_⟩ := normalStrictOn hd hΓ
  have hn' := fun h => hn ((hByNormal D y).mpr ⟨hy.1,h⟩)
  have hx := D.VNormal_subset_L2Gamma Γ hy
  refine ⟨y,hx,hy.1,hn',?_⟩
  intro v hv
  obtain ⟨g,u,hu,he⟩ := (boundaryTracking d hd D Γ hΓ τ T hτ hT y v hv).1 hx
  obtain ⟨q,hq,heq⟩ := (timeTraceHalf_iff D g 0 T).mp hu.regular
  obtain ⟨r,hr,ha⟩ := active_control hn (hτ.trans hT) hu
  refine ⟨g,u,q,hu,hq,heq,⟨r,hr,?_⟩,he⟩
  have hm : ae (timeMeasure 0 r) ≤ ae (timeMeasure 0 T) :=
    ae_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo le_rfl hr.2))
  filter_upwards [ha,hm heq] with t ht h
  change onWall D (q t) = g t at h
  exact ⟨ht,fun hz => ht (by rw [← h,hz,map_zero])⟩

/- The geometric area measure gives the ordinary Green pairing, with
the normalization factor of the Hausdorff measure canceled. -/
open scoped RealInnerProductSpace NNReal ENNReal

example {d : ℕ} [NeZero d] {D : Domain d} {u : D.Velocity} {h : D.Wall (Point d)}
    (hu : D.DivFree u) (ht : D.HasTrace u h) (q : Half D) :
    (∫ x, ⟪onWall D q x,D.componentWall h x⟫ ∂((μHE[d-1]).restrict (frontier D.carrier))) =
        normalDual D u q := by
  have H := normalDual_classical D hu ht q
  rw [L2.inner_def] at H
  let F := fun x => ⟪onWall D q x,D.componentWall h x⟫
  change (∫ x, F x ∂D.surface) = (Area.surfaceScale d : ℝ) * normalDual D u q at H
  rw [Area.surface_eq D, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] at H
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne') H

/- Prescribe the *same* weak reference in the two problems. Its tests
use neither a pressure nor a pointwise-in-time energy bound. -/
example (d : ℕ) (hd : d = 2 ∨ d = 3) (D : Domain d)
    (Γ Q : Set (Point d)) (hΓ : D.IsPatch Γ) (hQ : D.IsInteriorControl Q)
    (e : Point d) (he : ‖e‖ = 1) (τ T : ℝ) (hτ : 0 < τ) (hT : τ < T)
    (x : D.Velocity) (hx : x ∈ D.L2Gamma Γ) (z : D.Velocity) (hz : z ∈ D.H)
    (v : D.Path) (hv : FreeTests v 0 T) :
    (∃ g u, D.NormalControlled Γ x g u 0 T ∧ ∀ t ∈ Icc τ T, u t = v t) ∧
    (∀ P, D.IsPatch P → P ⊆ Γ →
      ∃ g u, D.NormalControlled Γ z g u 0 T ∧ D.SmoothBoundaryControl P 0 τ g ∧
        ∀ t ∈ Icc τ T, u t = v t) ∧
    ∃ ζ u, InteriorControl Q 0 τ ζ ∧ D.LerayHopf z (scalarForce e ζ) u 0 T ∧
      ∀ t ∈ Icc τ T, u t = v t := by
  have hf := (free_iff_tests (hτ.trans hT)).mpr hv
  exact ⟨(boundaryTracking d hd D Γ hΓ τ T hτ hT x v hf).1 hx,
    (boundaryTracking d hd D Γ hΓ τ T hτ hT z v hf).2 hz,
    interiorTracking d hd D e he Q hQ τ T hτ hT z hz v hf⟩
