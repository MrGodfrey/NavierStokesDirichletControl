module

public import NavierStokes.Energy.GalerkinBasis
public import NavierStokes.Energy.GalerkinForcing

/-!
# Galerkin equations on the spectral stages

Represent the force and the linear and bilinear forms by energy-space
Riesz representatives. The adjoint of the finite-stage lift then gives
their mass-space representatives. The test equations and energy identity
below are in the original energy scalar product.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

variable {V H E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {a b ν : ℝ} {P : Dynamics V} {f : ℝ → V}

namespace Dynamics

/-- Pull back an energy-space operator by a bounded lift. -/
noncomputable def pullLinear (J : E →L[ℝ] V) : (V →L[ℝ] V) →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E V E) (ContinuousLinearMap.adjoint J)).comp
    ((ContinuousLinearMap.compL ℝ E V V).flip J)

noncomputable def pull (P : Dynamics V) (J : E →L[ℝ] V) : Dynamics E where
  force t := ContinuousLinearMap.adjoint J (P.force t)
  linear t := pullLinear J (P.linear t)
  quad t := (pullLinear J).comp ((P.quad t).comp J)

theorem Regular.pull (h : P.Regular a b) (J : E →L[ℝ] V) : (P.pull J).Regular a b :=
  ⟨(ContinuousLinearMap.adjoint J).continuous.comp_continuousOn h.force,
    (pullLinear J).continuous.comp_continuousOn h.linear,
    continuousOn_const.clm_comp (h.quad.clm_comp continuousOn_const)⟩

theorem Cancel.pull (h : P.Cancel a b) (J : E →L[ℝ] V) : (P.pull J).Cancel a b := by
  intro t ht x
  change ⟪x, ContinuousLinearMap.adjoint J (P.quad t (J x) (J x))⟫ = 0
  rw [J.adjoint_inner_right, h t ht]

theorem pull_field (P : Dynamics V) (J : E →L[ℝ] V) (t : ℝ) (x : E) :
    (P.pull J).field t x = ContinuousLinearMap.adjoint J (P.field t (J x)) := by
  rw [field, field, map_add, map_add]
  rfl

theorem pull_test (P : Dynamics V) (J : E →L[ℝ] V) (ν t : ℝ) (x y : E) :
    ⟪y, ((P.pull J).viscous ν (gram J)).field t x⟫ =
      ⟪J y, P.field t (J x)⟫ - ν * ⟪J y, J x⟫ := by
  rw [viscous_field, pull_field, inner_sub_right, J.adjoint_inner_right,
    inner_smul_right, gram_inner]

theorem pull_work (hc : P.Cancel a b) (J : E →L[ℝ] V) (ν : ℝ) {t : ℝ} (ht : t ∈ Icc a b)
    (x : E) : ⟪x, ((P.pull J).viscous ν (gram J)).field t x⟫ =
      ⟪J x, P.force t⟫ + ⟪J x, P.linear t (J x)⟫ - ν * ‖J x‖ ^ 2 := by
  rw [pull_test, field, inner_add_right, inner_add_right, hc t ht, add_zero,
    real_inner_self_eq_norm_sq]

end Dynamics

variable {i : V →L[ℝ] H} (hc : IsCompactOperator i) (hi : Function.Injective i)

/-- Lift a Galerkin state into the energy space. -/
noncomputable def lift (n : ℕ) : stageH i n →L[ℝ] V :=
  (projectHV hc hi n).comp (stageH i n).subtypeL

theorem lift_image (n : ℕ) (y : stageH i n) : i (lift hc hi n y) = y :=
  (projectHV_image hc hi n y).trans (projectH_fix hc n y.property)

theorem lift_mem (n : ℕ) (y : stageH i n) : lift hc hi n y ∈ stageV i n :=
  projectHV_mem hc hi n y

noncomputable def datum (n : ℕ) (y : H) : stageH i n :=
  ⟨projectH hc n y, projectH_mem hc n y⟩

theorem lift_datum (n : ℕ) (v : V) : lift hc hi n (datum hc n (i v)) = projectV hc n v :=
  hi ((lift_image hc hi n _).trans (project_compat hc n v))

theorem datum_zero (n : ℕ) : datum hc n (0 : H) = 0 := Subtype.ext (map_zero (projectH hc n))

/-- Galerkin equations as an actual vector field on the finite-dimensional
subspace, defined also when that subspace is zero. -/
noncomputable def stageSystem (n : ℕ) (P : Dynamics V) (ν : ℝ) : Dynamics (stageH i n) := by
  letI := finite_stageH hc n
  exact (P.pull (lift hc hi n)).viscous ν (gram (lift hc hi n))

theorem solve_stage (n : ℕ) (hab : a ≤ b) (h : P.Regular a b)
    (hQ : P.Cancel a b) (ν : ℝ) (y₀ : H) :
    ∃ u, Solves (stageSystem hc hi n P ν).field a b (datum hc n y₀) u ∧
      ∀ v, Solves (stageSystem hc hi n P ν).field a b (datum hc n y₀) v → EqOn u v (Icc a b) := by
  let := finite_stageH hc n
  let J := lift hc hi n
  exact ((h.pull J).viscous ν (gram J)).solve hab _ (hQ.pull J)

theorem solve_stage_zero (n : ℕ) (hab : a ≤ b) (h : P.Regular a b)
    (hQ : P.Cancel a b) (ν : ℝ) :
    ∃ u, Solves (stageSystem hc hi n P ν).field a b 0 u ∧
      ∀ v, Solves (stageSystem hc hi n P ν).field a b 0 v → EqOn u v (Icc a b) := by
  simpa only [datum_zero] using solve_stage hc hi n hab h hQ ν 0

variable {n : ℕ} {y₀ : stageH i n} {u : ℝ → stageH i n}

theorem stage_test (hu : Solves (stageSystem hc hi n P ν).field a b y₀ u)
    (t : ℝ) (ht : t ∈ Icc a b) (y : stageH i n) :
    HasDerivWithinAt (fun s => ⟪y, u s⟫)
      (⟪lift hc hi n y, P.field t (lift hc hi n (u t))⟫ -
        ν * ⟪lift hc hi n y, lift hc hi n (u t)⟫) (Icc a b) t := by
  let := finite_stageH hc n
  have hd := (hasDerivWithinAt_const t (Icc a b) y).inner ℝ (hu.deriv t ht)
  rw [inner_zero_left, add_zero] at hd
  rw [← P.pull_test]
  exact hd

theorem stage_energy (hu : Solves (stageSystem hc hi n P ν).field a b y₀ u)
    (hQ : P.Cancel a b) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => ‖u s‖ ^ 2)
      (2 * (⟪lift hc hi n (u t), P.force t⟫ +
        ⟪lift hc hi n (u t), P.linear t (lift hc hi n (u t))⟫ -
        ν * ‖lift hc hi n (u t)‖ ^ 2)) (Icc a b) t := by
  let := finite_stageH hc n
  rw [← Dynamics.pull_work hQ _ ν ht]
  exact (hu.deriv t ht).norm_sq

/-- Time-dependent source specified by its energy Riesz representative. -/
noncomputable def stageSource (n : ℕ) (f : ℝ → V) (t : ℝ) : stageH i n := by
  letI := finite_stageH hc n
  exact ContinuousLinearMap.adjoint (lift hc hi n) (f t)

theorem stageSource_test (n : ℕ) (f : ℝ → V) (t : ℝ) (y : stageH i n) :
    ⟪y, stageSource hc hi n f t⟫ = ⟪lift hc hi n y, f t⟫ := by
  let := finite_stageH hc n
  exact (lift hc hi n).adjoint_inner_right y (f t)

noncomputable def forcedStage (n : ℕ) (P : Dynamics V) (ν : ℝ) (f : ℝ → V)
    (t : ℝ) (x : stageH i n) : stageH i n :=
  (stageSystem hc hi n P ν).field t x + stageSource hc hi n f t

theorem solve_stage_L2 (n : ℕ) (hab : a ≤ b) (h : P.Regular a b)
    (hQ : P.Cancel a b) (ν : ℝ) (y₀ : H) (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    ∃ u, SolvesAE (forcedStage hc hi n P ν f) a b (datum hc n y₀) u ∧
      ∀ v, SolvesAE (forcedStage hc hi n P ν f) a b (datum hc n y₀) v →
        EqOn u v (Icc a b) := by
  let := finite_stageH hc n
  let J := lift hc hi n
  exact ((h.pull J).viscous ν (gram J)).solve_L2 hab _ (hQ.pull J)
    (hf.continuousLinearMap_comp (ContinuousLinearMap.adjoint J))

theorem stage_test_ae (hu : SolvesAE (forcedStage hc hi n P ν f) a b y₀ u) :
    ∀ᵐ t, t ∈ Icc a b → ∀ y : stageH i n,
      HasDerivAt (fun s => ⟪y, u s⟫)
        (⟪lift hc hi n y, P.field t (lift hc hi n (u t))⟫ -
          ν * ⟪lift hc hi n y, lift hc hi n (u t)⟫ + ⟪lift hc hi n y, f t⟫) t := by
  let := finite_stageH hc n
  filter_upwards [hu.deriv] with t hd ht y
  have h := (hasDerivAt_const t y).inner ℝ (hd (Icc_subset_uIcc ht))
  rw [inner_zero_left, add_zero, forcedStage, inner_add_right, stageSource_test] at h
  rw [← P.pull_test]
  exact h

theorem stage_energy_ae (hu : SolvesAE (forcedStage hc hi n P ν f) a b y₀ u)
    (hQ : P.Cancel a b) :
    ∀ᵐ t, t ∈ Icc a b → HasDerivAt (fun s => ‖u s‖ ^ 2)
      (2 * (⟪lift hc hi n (u t), P.force t⟫ +
        ⟪lift hc hi n (u t), P.linear t (lift hc hi n (u t))⟫ -
        ν * ‖lift hc hi n (u t)‖ ^ 2 + ⟪lift hc hi n (u t), f t⟫)) t := by
  let := finite_stageH hc n
  filter_upwards [hu.deriv] with t hd ht
  have h := (hd (Icc_subset_uIcc ht)).norm_sq
  rw [forcedStage, inner_add_right, stageSource_test] at h
  rw [← Dynamics.pull_work hQ _ ν ht]
  exact h

end NavierStokes.Energy.Galerkin
