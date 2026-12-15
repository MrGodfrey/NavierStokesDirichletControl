module

public import NavierStokes.Theorems.BoundaryDensity
public import NavierStokes.Spaces.TangentDensity
public import NavierStokes.Remainder.BodyJet
public import NavierStokes.Spaces.AreaFlux
public import NavierStokes.Spaces.HKernel
public import NavierStokes.Stokes.PressureGradient

/-! # Checks of the boundary state space and the pressure formulation

On every domain a constant coordinate field is admissible on the whole wall
and lies outside H. Removing its tangential trace gives a normal target with
nonzero trace and zero total flux. We use the actual boundary theorems at
these data. Separately, we compare the pressure equation with testing against
all compactly supported solenoidal fields.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Review

variable {d : ℕ} (D : Domain d)

/-- The vector built from the weak derivatives of a smooth jet is its gradient. -/
theorem smoothGradient {f : Point d → ℝ} {z : D.Jet ℝ} (hz : D.Represents z f) :
    ⇑(D.vectorize z.snd) =ᵐ[D.bulk] gradient f := by
  filter_upwards [D.vectorize_ae z.snd, Filter.eventually_all.mpr hz.2.2] with x h hx
  ext i
  rw [h i, hx i,← inner_gradient_left]
  simp [axis, EuclideanSpace.inner_single_right, -inner_gradient_left]

/-- Weak impermeability and zero divergence, tested against all H¹ scalars.
There is no H¹ condition on the velocity itself. -/
theorem hBySobolev [NeZero d] (u : D.Velocity) :
    u ∈ D.H ↔ ∀ v : D.Bulk ℝ, ∀ g, D.HasGrad v g → ⟪D.vectorize g, u⟫ = 0 := by
  constructor
  · intro hu v g hg
    let S := {z : D.Jet ℝ | ⟪D.vectorize z.snd, u⟫ = 0}
    have hs : IsClosed S :=
      isClosed_eq ((D.vectorize.continuous.comp (WithLp.continuous_snd 2 (D.Bulk ℝ) _)).inner continuous_const)
        continuous_const
    change WithLp.toLp 2 (v, g) ∈ S
    refine closure_minimal ?_ hs hg.smooth_density
    rintro z ⟨f, hf, hc⟩
    change ⟪D.vectorize z.snd, u⟫ = 0
    have ht : D.vectorize z.snd ∈ D.testGradients univ :=
      ⟨f, hf.1, hc, subset_univ _, smoothGradient D hf⟩
    exact (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ht)
  intro h
  apply (Domain.Gauss.solenoidal_iff D u univ).mpr
  intro φ hφ _ _
  obtain ⟨z, hz⟩ := D.exists_smooth_scalar hφ
  have he := h _ _ hz.hasGrad
  rw [L2.inner_def] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [smoothGradient D hz] with x hx
  rw [hx]

/-- The constant field in the chosen direction is in the first admissible class
and violates the ambient gradient test for H. -/
theorem fullWallStrict [NeZero d] (i : Fin d) :
    ∃ u ∈ D.VGamma (frontier D.carrier),
      (⇑u =ᵐ[D.bulk] fun _ => axis i) ∧ u ∉ D.H := by
  have hm := D.continuous_mem_bulk (continuous_const (y := axis i))
  let u := hm.toLp _
  have hu : ⇑u =ᵐ[D.bulk] fun _ => axis i := hm.coeFn_toLp
  have hs : D.SmoothSolenoidal (fun _ => axis i) := by
    refine ⟨contDiffOn_const, ?_⟩
    intro x _
    simp
  have hr : D.Represents (WithLp.toLp 2 (u, (0 : D.Derivs (Point d)))) (fun _ => axis i) := by
    refine ⟨contDiff_const, hu, fun j => ?_⟩
    filter_upwards [Lp.coeFn_zero (Point d) 2 D.bulk] with x hx
    change (0 : D.Velocity) x = _
    have hz : (0 : D.Velocity) x = 0 := hx
    rw [hz]
    simp
  have hg : D.H1 u := ⟨_, hr.hasGrad⟩
  obtain ⟨w, hw⟩ := hg.existsUnique_trace.exists
  refine ⟨u, ⟨Remainder.divFree_smooth hs hu, w, hw, ?_⟩, hu, ?_⟩
  · filter_upwards [D.ae_boundary] with x hx using fun hx' => (hx' hx).elim
  intro h
  let P := EuclideanSpace.proj (𝕜 := ℝ) i
  have hp := (Domain.H_ambient_fderiv h P.contDiff).2
  have hi : (∫ x, (1 : ℝ) ∂D.bulk) = 0 := by
    refine (integral_congr_ae ?_).trans hp
    filter_upwards [hu] with x hx
    rw [P.fderiv, hx]
    change 1 = (axis i) i
    simp [axis]
  have hpos := ENNReal.toReal_pos (D.isOpen.measure_pos volume D.connected.nonempty).ne'
    D.bounded.measure_lt_top.ne
  rw [integral_const, Measure.real, Domain.bulk, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one] at hi
  exact hpos.ne' hi

/-- The normal target space contains data with nonzero boundary trace. -/
theorem normalStrict [NeZero d] (i : Fin d) :
    ∃ y ∈ D.VNormal (frontier D.carrier), ∃ h : D.Wall ℝ,
      D.HasTrace y (D.normalWall h) ∧ h ≠ 0 ∧ (∫ x, h x ∂D.surface) = 0 := by
  obtain ⟨u, hu, _, hnu⟩ := fullWallStrict D i
  obtain ⟨v, hv, h⟩ := D.subtract_tangent hu
  obtain ⟨g, hg, _, _, hz⟩ := Domain.VNormal_flux h
  refine ⟨u - v, h, g, hg, fun he => hnu ?_, hz⟩
  have ht := (Domain.normalWall_mem_H_iff hg h.1).mpr he
  simpa [Domain.H] using (D.solenoidal univ).add_mem ht hv

/-- Equality of actual traces, with the same path and errors. -/
theorem exactTerminal {Γ : Set (Point d)} {x y : D.Velocity} {T η : ℝ}
    (z : D.BoundaryApproximation Γ x y T η) (hy : y ∈ D.VNormal Γ) :
    ∃ g u, D.NormalControlled Γ x g u 0 T ∧ ContinuousWithinAt u (Icc 0 T) T ∧
      ‖u T - y‖ < η ∧ D.SmallH1 (u T - y) η ∧
      ∀ w, D.HasTrace y w → D.HasTrace (u T) w := by
  obtain ⟨g, u, hu, ht, he, hh⟩ := z
  obtain ⟨hv, h1⟩ := hh hy
  refine ⟨g, u, hu, ht, he, h1, ?_⟩
  intro w hw
  simpa using hv.2.zero_trace.add hw

/-- Existence of the pressure is equivalent to the solenoidal test condition. -/
theorem testPressure {a b : ℝ} {u : D.Path} {f : Force d}
    (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f) :
    (∃ p : D.Pressure a b, Domain.Momentum u f p) ↔
      Pressure.SolenoidalTests (fun i => Pressure.residual i hu hf) := by
  simp_rw [Pressure.momentum_iff hu hf]
  exact Pressure.pressure_iff

/-- Instantiate both boundary theorems with an initial state outside H. The
tracking path follows the prescribed continuation, and the approximation path
attains the nonzero target trace exactly for every requested accuracy. -/
theorem boundaryNonzeroTrace (hd : d = 2 ∨ d = 3) {τ T : ℝ} (hτ : 0 < τ) (hT : τ < T) :
    let Γ := frontier D.carrier
    ∃ x ∈ D.L2Gamma Γ, x ∉ D.H ∧
      (∀ v : D.Path, D.Free v 0 T →
        ∃ g u, D.NormalControlled Γ x g u 0 T ∧ ∀ t ∈ Icc τ T, u t = v t) ∧
      ∃ y ∈ D.VNormal Γ, ∃ h : D.Wall ℝ, D.HasTrace y (D.normalWall h) ∧
        h ≠ 0 ∧ (∫ z, h z ∂D.surface) = 0 ∧
        ∀ η : ℝ, 0 < η → ∃ g u, D.NormalControlled Γ x g u 0 T ∧
          ContinuousWithinAt u (Icc 0 T) T ∧ ‖u T - y‖ < η ∧
          D.SmallH1 (u T - y) η ∧ D.HasTrace (u T) (D.normalWall h) := by
  intro Γ
  have : NeZero d := ⟨by omega⟩
  obtain ⟨x, hx, _, hn⟩ := fullWallStrict D 0
  have hx' : x ∈ D.L2Gamma Γ := subset_closure hx
  obtain ⟨y, hy, h, ht, hne, hz⟩ := normalStrict D 0
  refine ⟨x, hx', hn, fun v hv =>
    (boundaryTracking d hd D Γ D.wall_patch τ T hτ hT x v hv).1 hx', y, hy, h, ht, hne, hz, ?_⟩
  intro η hη
  have z := boundaryDensity d hd D Γ D.wall_patch T (hτ.trans hT) x hx' y
    (D.VNormal_subset_L2Gamma Γ hy) η hη
  obtain ⟨g, u, hu, hc, he, hs, ht'⟩ := exactTerminal D z hy
  exact ⟨g, u, hu, hc, he, hs, ht' _ ht⟩

end NavierStokes.Review
