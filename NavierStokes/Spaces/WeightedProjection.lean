module

public import NavierStokes.Spaces.VGraph
public import NavierStokes.Energy.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted projection on the full zero-trace solenoidal graph

The parameter is any positive spatial scale. The input and all matrix
products may be arbitrary ambient L² fields. Both the output and the test
velocity in the variational identity belong to the physical V space.
-/

@[expose] public section

open Set NavierStokes.Energy
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {δ : ℝ}

/-- Scaling the derivative coordinate by a positive number preserves
closedness of the full weak gradient graph with the V constraints. -/
theorem weightedGraph_isClosed (hδ : 0 < δ) :
    IsClosed (scaledGraph D.VGradient δ : Set (D.Jet (Point d))) := by
  let F : D.Jet (Point d) →L[ℝ] D.Jet (Point d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ D.Velocity (D.Derivs (Point d))).symm.toContinuousLinearMap ∘L
    (WithLp.fstL 2 ℝ D.Velocity (D.Derivs (Point d))).prod
      (δ⁻¹ • WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d)))
  have he : (scaledGraph D.VGradient δ : Set (D.Jet (Point d))) =
      F ⁻¹' (D.VGraph : Set (D.Jet (Point d))) := by
    ext z
    change z ∈ scaledGraph D.VGradient δ ↔
      WithLp.toLp 2 (z.fst, δ⁻¹ • z.snd) ∈ D.VGraph
    rw [D.mem_VGraph_iff]
    change _ ↔ z.fst ∈ D.V ∧ D.HasGrad z.fst (δ⁻¹ • z.snd)
    constructor
    · rintro ⟨u, hu⟩
      change WithLp.toLp 2 ((u : D.Velocity), δ • D.VGradient u) = z at hu
      subst z
      change (u : D.Velocity) ∈ D.V ∧ D.HasGrad (u : D.Velocity) (δ⁻¹ • δ • D.VGradient u)
      rw [inv_smul_smul₀ hδ.ne']
      exact ⟨u.property, D.hasGrad_VGradient u⟩
    · rintro ⟨hu, hg⟩
      let u : D.VSpace := ⟨z.fst, hu⟩
      refine ⟨u, ?_⟩
      change WithLp.toLp 2 (z.fst, δ • D.VGradient u) = z
      rw [(D.hasGrad_VGradient u).unique hg, smul_inv_smul₀ hδ.ne']
      rfl
  rw [he]
  exact D.VGraph_isClosed.preimage F.continuous

theorem weightedGraph_complete (hδ : 0 < δ) : CompleteSpace (scaledGraph D.VGradient δ) :=
  completeSpace_coe_iff_isComplete.mpr (D.weightedGraph_isClosed hδ).isComplete

/-- The compressed weighted projection as a map on ambient velocities. -/
def smoothVelocity (hδ : 0 < δ) : D.Velocity →L[ℝ] D.Velocity :=
  letI := D.weightedGraph_complete hδ
  smoothing (scaledGraph D.VGradient δ)

/-- Membership in V and the actual weak derivative bound in a single statement. -/
theorem smoothVelocity_spec (hδ : 0 < δ) (f : D.Velocity) :
    ∃ v : D.VSpace, (v : D.Velocity) = D.smoothVelocity hδ f ∧ ‖D.VGradient v‖ ≤ δ⁻¹ * ‖f‖ := by
  let := D.weightedGraph_complete hδ
  exact (graph_cut D.VGradient hδ 0 f).2

/-- Output with the full solenoidal and boundary constraints bundled. -/
def smoothV (hδ : 0 < δ) : D.Velocity →L[ℝ] D.VSpace :=
  (D.smoothVelocity hδ).codRestrict D.VSpace fun f => by
    obtain ⟨v, hv, _⟩ := D.smoothVelocity_spec hδ f
    rw [← hv]
    exact v.property

@[simp] theorem coe_smoothV (hδ : 0 < δ) (f : D.Velocity) :
    (D.smoothV hδ f : D.Velocity) = D.smoothVelocity hδ f := rfl

theorem smoothVelocity_isSelfAdjoint (hδ : 0 < δ) : IsSelfAdjoint (D.smoothVelocity hδ) := by
  let := D.weightedGraph_complete hδ
  exact smoothing_isSelfAdjoint (scaledGraph D.VGradient δ)

theorem smoothVelocity_norm_le (hδ : 0 < δ) (f : D.Velocity) :
    ‖D.smoothVelocity hδ f‖ ≤ ‖f‖ := by
  let := D.weightedGraph_complete hδ
  exact norm_smoothing_le (scaledGraph D.VGradient δ) f

theorem smoothV_grad_le (hδ : 0 < δ) (f : D.Velocity) :
    δ * ‖D.VGradient (D.smoothV hδ f)‖ ≤ ‖f‖ := by
  obtain ⟨v, hv, hg⟩ := D.smoothVelocity_spec hδ f
  have he : v = D.smoothV hδ f := Subtype.ext hv
  rw [← he]
  exact (le_inv_mul_iff₀ hδ).mp hg

theorem norm_sub_smoothVelocity_le (hδ : 0 < δ) (v : D.VSpace) :
    ‖(v : D.Velocity) - D.smoothVelocity hδ v‖ ≤ δ * ‖D.VGradient v‖ := by
  let := D.weightedGraph_complete hδ
  exact (graph_cut D.VGradient hδ v 0).1

theorem smoothVelocity_dual_le (hδ : 0 < δ) (f : D.Velocity) (v : D.VSpace) :
    |⟪f - D.smoothVelocity hδ f, (v : D.Velocity)⟫| ≤ δ * ‖f‖ * ‖D.VGradient v‖ := by
  let := D.weightedGraph_complete hδ
  exact abs_inner_sub_smoothing_le _ hδ.le f (mem_scaledGraph D.VGradient δ v)

/-- The second coordinate of the orthogonal projection is precisely the
scaled weak gradient of the first coordinate. -/
theorem smoothV_projection (hδ : 0 < δ) (f : D.Velocity) :
    letI := D.weightedGraph_complete hδ
    (scaledGraph D.VGradient δ).starProjection (WithLp.toLp 2 (f, 0)) =
      WithLp.toLp 2 (D.smoothVelocity hδ f, δ • D.VGradient (D.smoothV hδ f)) := by
  let := D.weightedGraph_complete hδ
  obtain ⟨v, hv⟩ := smoothingLift_mem (scaledGraph D.VGradient δ) f
  change WithLp.toLp 2 ((v : D.Velocity), δ • D.VGradient v) =
    smoothingLift (scaledGraph D.VGradient δ) f at hv
  have he : v = D.smoothV hδ f := Subtype.ext (congrArg WithLp.fst hv)
  subst v
  exact hv.symm

/-- Weak resolvent identity for arbitrary V tests. This is an exact
orthogonality identity in the scaled product, with no pressure term. -/
theorem smoothV_variational (hδ : 0 < δ) (f : D.Velocity) (v : D.VSpace) :
    ⟪D.smoothVelocity hδ f, (v : D.Velocity)⟫ +
      δ ^ 2 * ⟪D.VGradient (D.smoothV hδ f), D.VGradient v⟫ = ⟪f, (v : D.Velocity)⟫ := by
  let := D.weightedGraph_complete hδ
  have ho := Submodule.starProjection_inner_eq_zero (WithLp.toLp 2 (f, 0)) _
    (mem_scaledGraph D.VGradient δ v)
  rw [D.smoothV_projection hδ f] at ho
  change ⟪f - D.smoothVelocity hδ f, (v : D.Velocity)⟫ +
    ⟪(0 : D.Derivs (Point d)) - δ • D.VGradient (D.smoothV hδ f), δ • D.VGradient v⟫ = 0 at ho
  rw [inner_sub_left, inner_sub_left, inner_zero_left, real_inner_smul_left,
    real_inner_smul_right] at ho
  linarith only [ho]

/-- Orthogonal decomposition of the squared distance to any competing jet. -/
theorem smoothV_pythagoras (hδ : 0 < δ) (f : D.Velocity) (v : D.VSpace) :
    ‖f - (v : D.Velocity)‖ ^ 2 + δ ^ 2 * ‖D.VGradient v‖ ^ 2 =
      (‖f - D.smoothVelocity hδ f‖ ^ 2 + δ ^ 2 * ‖D.VGradient (D.smoothV hδ f)‖ ^ 2) +
      (‖D.smoothVelocity hδ f - (v : D.Velocity)‖ ^ 2 +
        δ ^ 2 * ‖D.VGradient (D.smoothV hδ f) - D.VGradient v‖ ^ 2) := by
  have hu := D.smoothV_variational hδ f (D.smoothV hδ f)
  rw [coe_smoothV, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hu
  simp only [norm_sub_sq_real]
  linarith only [hu, D.smoothV_variational hδ f v]

theorem smoothV_minimal (hδ : 0 < δ) (f : D.Velocity) (v : D.VSpace) :
    ‖f - D.smoothVelocity hδ f‖ ^ 2 + δ ^ 2 * ‖D.VGradient (D.smoothV hδ f)‖ ^ 2 ≤
      ‖f - (v : D.Velocity)‖ ^ 2 + δ ^ 2 * ‖D.VGradient v‖ ^ 2 := by
  rw [D.smoothV_pythagoras hδ f v]
  exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The smoothing also contracts the gradient norm of data in V. -/
theorem smoothV_grad_contraction (hδ : 0 < δ) (v : D.VSpace) :
    ‖D.VGradient (D.smoothV hδ v)‖ ≤ ‖D.VGradient v‖ := by
  have h := D.smoothV_minimal hδ v v
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_left (sq_nonneg _)).trans h) (pow_pos hδ 2)

/-- Energy split for ambient input. The two derivative terms in the
product-space projection and its residual have the same norm. -/
theorem smoothV_norm_identity (hδ : 0 < δ) (f : D.Velocity) :
    ‖f‖ ^ 2 = ‖D.smoothVelocity hδ f‖ ^ 2 + ‖f - D.smoothVelocity hδ f‖ ^ 2 +
      2 * δ ^ 2 * ‖D.VGradient (D.smoothV hδ f)‖ ^ 2 := by
  have hu := D.smoothV_variational hδ f (D.smoothV hδ f)
  rw [coe_smoothV, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hu
  rw [norm_sub_sq_real]
  linarith only [hu]

/-- In particular the operator vanishes on the orthogonal complement of
all admissible V tests, without any density theorem for V in H. -/
theorem smoothVelocity_eq_zero_of_orthogonal (hδ : 0 < δ) {f : D.Velocity}
    (hf : ∀ v : D.VSpace, ⟪f, (v : D.Velocity)⟫ = 0) : D.smoothVelocity hδ f = 0 := by
  have hu := D.smoothV_variational hδ f (D.smoothV hδ f)
  rw [hf, coe_smoothV, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hu
  have hz : ‖D.smoothVelocity hδ f‖ ^ 2 ≤ 0 :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq hu
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

end NavierStokes.Domain
