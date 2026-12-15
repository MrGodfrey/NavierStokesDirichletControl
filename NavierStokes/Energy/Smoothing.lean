module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph projection in the modified energy

Take the orthogonal projection of `(f,0)` onto a complete subspace `M` of
`H ×₂ F` and retain its first coordinate. In applications `H` is the ambient
velocity space and `M` is the graph of the scaled gradient on either the
Galerkin space or the full test space. Only graph membership and completeness
are needed. In particular the compressed operator need not be idempotent.

The factor `τ` in the test is 1 for (eq:h) and `δ^2` for the faster phase
in the three-dimensional scalar-control argument.
-/

@[expose] public section

noncomputable section

namespace NavierStokes.Energy

open scoped RealInnerProductSpace

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable (M : Submodule ℝ (WithLp 2 (H × F))) [CompleteSpace M]

/-- Both coordinates of the projection of `(f,0)`. -/
def smoothingLift : H →L[ℝ] WithLp 2 (H × F) :=
  M.starProjection ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ H F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ H F

/-- The bounded velocity operator obtained by compression. -/
def smoothing : H →L[ℝ] H :=
  WithLp.fstL 2 ℝ H F ∘L smoothingLift M

theorem smoothingLift_mem (f : H) : smoothingLift M f ∈ M :=
  M.starProjection_apply_mem (WithLp.toLp 2 (f, (0 : F)))

theorem norm_smoothingLift_le (f : H) : ‖smoothingLift M f‖ ≤ ‖f‖ :=
  (M.norm_starProjection_apply_le (WithLp.toLp 2 (f, (0 : F)))).trans_eq
    (WithLp.norm_toLp_fst 2 H F f)

theorem norm_smoothing_le (f : H) : ‖smoothing M f‖ ≤ ‖f‖ :=
  (WithLp.norm_fst_le (α := H) (x := smoothingLift M f)).trans (norm_smoothingLift_le M f)

theorem opNorm_smoothing_le : ‖smoothing M‖ ≤ 1 := by
  refine (smoothing M).opNorm_le_bound zero_le_one (fun f => ?_)
  rw [one_mul]
  exact norm_smoothing_le M f

theorem inner_smoothing (x y : H) :
    ⟪smoothing M x, y⟫ = ⟪x, smoothing M y⟫ := by
  have h := M.inner_starProjection_left_eq_right (WithLp.toLp 2 (x, (0 : F)))
    (WithLp.toLp 2 (y, (0 : F)))
  change ⟪smoothing M x, y⟫ + ⟪(smoothingLift M x).snd, (0 : F)⟫ =
    ⟪x, smoothing M y⟫ + ⟪(0 : F), (smoothingLift M y).snd⟫ at h
  simpa only [inner_zero_left, inner_zero_right, add_zero] using h

theorem smoothing_isSelfAdjoint [CompleteSpace H] : IsSelfAdjoint (smoothing M) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (inner_smoothing M)

/-- The approximation half of (eq:cut), by comparison with `(w,δ • g)`. -/
theorem norm_sub_smoothing_le {δ : ℝ} (hδ : 0 ≤ δ) {w : H} {g : F}
    (hw : WithLp.toLp 2 (w, δ • g) ∈ M) :
    ‖w - smoothing M w‖ ≤ δ * ‖g‖ := by
  let x := WithLp.toLp 2 (w, (0 : F))
  calc
    ‖w - smoothing M w‖ ≤ ‖x - M.starProjection x‖ :=
      WithLp.norm_fst_le (α := H) (x := x - M.starProjection x)
    _ = Metric.infDist x M := by rw [← dist_eq_norm, M.dist_starProjection_eq_infDist]
    _ ≤ dist x (WithLp.toLp 2 (w, δ • g)) := Metric.infDist_le_dist_of_mem hw
    _ = δ * ‖g‖ := by
      rw [dist_eq_norm, show x = WithLp.toLp 2 (w, (0 : F)) from rfl,
        ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, zero_sub, WithLp.norm_toLp_snd,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]

/-- The regularization half of (eq:cut). The witness is the actual gradient
when `M` is the scaled graph, even for input outside the velocity subspace. -/
theorem smoothing_mem_and_grad_le {δ : ℝ} (hδ : 0 < δ) (f : H) :
    ∃ g : F, WithLp.toLp 2 (smoothing M f, δ • g) ∈ M ∧ δ * ‖g‖ ≤ ‖f‖ := by
  refine ⟨δ⁻¹ • (smoothingLift M f).snd, ?_, ?_⟩
  · rw [smul_inv_smul₀ hδ.ne']
    exact smoothingLift_mem M f
  · have he (z : F) : δ * ‖z‖ = ‖δ • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    rw [he, smul_inv_smul₀ hδ.ne']
    exact (WithLp.norm_snd_le (α := H) (x := smoothingLift M f)).trans (norm_smoothingLift_le M f)

/-- Dual approximation for the uncancelled compact-mode residual. -/
theorem abs_inner_sub_smoothing_le {δ : ℝ} (hδ : 0 ≤ δ) (f : H) {φ : H} {g : F}
    (hφ : WithLp.toLp 2 (φ, δ • g) ∈ M) :
    |⟪f - smoothing M f, φ⟫| ≤ δ * ‖f‖ * ‖g‖ := by
  rw [inner_sub_left, inner_smoothing, ← inner_sub_right]
  calc
    _ ≤ ‖f‖ * ‖φ - smoothing M φ‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (δ * ‖g‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_smoothing_le M hδ hφ) (norm_nonneg _)
    _ = _ := by ring

/-- Bilinear bound used in both the strain and the slow derivative terms. -/
theorem abs_inner_apply_le (A : H →L[ℝ] H) (x y : H) :
    |⟪A x, y⟫| ≤ ‖A‖ * ‖x‖ * ‖y‖ :=
  (abs_real_inner_le_norm _ _).trans <|
    mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _)

/-- (eq:strain) with constant twice the operator norm. -/
theorem strain_le {δ : ℝ} (hδ : 0 < δ) {w : H} {g : F}
    (hw : WithLp.toLp 2 (w, δ • g) ∈ M) (A : H →L[ℝ] H) :
    δ⁻¹ * |⟪A w, w⟫ - ⟪A (smoothing M w), smoothing M w⟫| ≤
      2 * ‖A‖ * ‖g‖ * ‖w‖ := by
  let v := smoothing M w
  have hv : ‖v‖ ≤ ‖w‖ := norm_smoothing_le M w
  have hd : ‖w - v‖ ≤ δ * ‖g‖ := norm_sub_smoothing_le M hδ.le hw
  have he : ⟪A w, w⟫ - ⟪A v, v⟫ = ⟪A (w - v), w⟫ + ⟪A v, w - v⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  apply (inv_mul_le_iff₀ hδ).mpr
  rw [he]
  calc
    _ ≤ |⟪A (w - v), w⟫| + |⟪A v, w - v⟫| := abs_add_le _ _
    _ ≤ ‖A‖ * ‖w - v‖ * ‖w‖ + ‖A‖ * ‖v‖ * ‖w - v‖ :=
      add_le_add (abs_inner_apply_le A _ _) (abs_inner_apply_le A _ _)
    _ ≤ ‖A‖ * (δ * ‖g‖) * ‖w‖ + ‖A‖ * ‖w‖ * (δ * ‖g‖) := by gcongr
    _ = _ := by ring

/-- The correction amplitude `c` is independent of the graph scale. -/
def modifiedEnergy (c : ℝ) (B : H →L[ℝ] H) (w : H) : ℝ :=
  ‖w‖ ^ 2 / 2 + c * ⟪B (smoothing M w), smoothing M w⟫

theorem abs_correction_le (c : ℝ) (B : H →L[ℝ] H) (w : H) :
    |c * ⟪B (smoothing M w), smoothing M w⟫| ≤ |c| * ‖B‖ * ‖w‖ ^ 2 := by
  have hv := norm_smoothing_le M w
  rw [abs_mul]
  calc
    _ ≤ |c| * (‖B‖ * ‖smoothing M w‖ * ‖smoothing M w‖) :=
      mul_le_mul_of_nonneg_left (abs_inner_apply_le B _ _) (abs_nonneg _)
    _ ≤ |c| * (‖B‖ * ‖w‖ * ‖w‖) := by gcongr
    _ = _ := by ring

/-- Equivalence in (eq:corrected) for both choices of the time scale. -/
theorem modifiedEnergy_bounds {c : ℝ} {B : H →L[ℝ] H} (hc : |c| * ‖B‖ ≤ 1/4) (w : H) :
    ‖w‖ ^ 2 / 4 ≤ modifiedEnergy M c B w ∧ modifiedEnergy M c B w ≤ 3 * ‖w‖ ^ 2 / 4 := by
  have h := abs_le.mp ((abs_correction_le M c B w).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖w‖)))
  unfold modifiedEnergy
  constructor <;> linarith only [h.1, h.2]

/-- A signed multiplier. The second bound loses one power of `δ` and the
second coordinate of the graph retains the correct sign. -/
theorem scaled_smoothing_bounds {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (f : H) :
    ‖(a * δ) • smoothing M f‖ ≤ |a| * δ * ‖f‖ ∧
    ∃ g : F, WithLp.toLp 2 ((a * δ) • smoothing M f, δ • g) ∈ M ∧ ‖g‖ ≤ |a| * ‖f‖ := by
  have hs (x : H) : ‖(a * δ) • x‖ = |a| * δ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
  constructor
  · rw [hs]
    exact mul_le_mul_of_nonneg_left (norm_smoothing_le M f) (mul_nonneg (abs_nonneg _) hδ.le)
  · obtain ⟨g, hg, hb⟩ := smoothing_mem_and_grad_le M hδ ((a * δ) • f)
    rw [map_smul] at hg
    refine ⟨g, hg, le_of_mul_le_mul_left ?_ hδ⟩
    rw [hs] at hb
    exact hb.trans_eq (by ring)

/-- The test paired against the time derivative. -/
def correctionTest (δ τ : ℝ) (B : H →L[ℝ] H) (w : H) : H :=
  (2 * τ * δ) • smoothing M (B (smoothing M w))

theorem inner_correctionTest (δ τ : ℝ) (B : H →L[ℝ] H) (w z : H) :
    ⟪z, correctionTest M δ τ B w⟫ = 2 * τ * δ * ⟪smoothing M z, B (smoothing M w)⟫ := by
  rw [correctionTest, real_inner_smul_right, inner_smoothing]

/-- (eq:h), including membership needed for testing the Galerkin equation. -/
theorem correctionTest_bounds {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (B : H →L[ℝ] H) (w : H) :
    ‖correctionTest M δ τ B w‖ ≤ 2 * τ * δ * ‖B‖ * ‖w‖ ∧
    ∃ g : F, WithLp.toLp 2 (correctionTest M δ τ B w, δ • g) ∈ M ∧
      ‖g‖ ≤ 2 * τ * ‖B‖ * ‖w‖ := by
  have hB := (B.le_opNorm (smoothing M w)).trans
    (mul_le_mul_of_nonneg_left (norm_smoothing_le M w) (norm_nonneg _))
  have ha : 0 ≤ 2 * τ := mul_nonneg (by norm_num) hτ
  obtain ⟨hn, g, hg, hb⟩ := scaled_smoothing_bounds M hδ (2 * τ) (B (smoothing M w))
  rw [abs_of_nonneg ha] at hn hb
  refine ⟨hn.trans ?_, g, hg, hb.trans ?_⟩
  · rw [mul_assoc (2 * τ * δ)]
    exact mul_le_mul_of_nonneg_left hB (mul_nonneg ha hδ.le)
  · rw [mul_assoc (2 * τ)]
    exact mul_le_mul_of_nonneg_left hB ha

/-- Bounds on the compact-mode corrector `-λ² S_λ f` for the primitive `f`. -/
theorem compact_corrector_bounds {δ : ℝ} (hδ : 0 < δ) (f : H) :
    ‖(-(δ ^ 2)) • smoothing M f‖ ≤ δ ^ 2 * ‖f‖ ∧
    ∃ g : F, WithLp.toLp 2 ((-(δ ^ 2)) • smoothing M f, δ • g) ∈ M ∧ ‖g‖ ≤ δ * ‖f‖ := by
  simpa only [neg_mul, abs_neg, abs_of_pos hδ, sq] using scaled_smoothing_bounds M hδ (-δ) f

section Graph

variable {V : Submodule ℝ H} (D : V →ₗ[ℝ] F)

/-- Scaled graph of a linear operator on the test space. No ambient boundedness
of the gradient is assumed. -/
def scaledGraph (δ : ℝ) : Submodule ℝ (WithLp 2 (H × F)) :=
  LinearMap.range ((WithLp.linearEquiv 2 ℝ (H × F)).symm.toLinearMap.comp
    (V.subtype.prod (δ • D)))

theorem mem_scaledGraph (δ : ℝ) (w : V) :
    WithLp.toLp 2 ((w : H), δ • D w) ∈ scaledGraph D δ :=
  ⟨w, rfl⟩

theorem mem_scaledGraph_iff {δ : ℝ} (hδ : 0 < δ) {x : H} {g : F} :
    WithLp.toLp 2 (x, δ • g) ∈ scaledGraph D δ ↔ ∃ v : V, (v : H) = x ∧ D v = g := by
  constructor
  · rintro ⟨v, hv⟩
    change WithLp.toLp 2 ((v : H), δ • D v) = WithLp.toLp 2 (x, δ • g) at hv
    obtain ⟨hx, hg⟩ := Prod.mk.inj (WithLp.toLp_injective 2 hv)
    exact ⟨v, hx, smul_right_injective F hδ.ne' hg⟩
  · rintro ⟨v, rfl, rfl⟩
    exact mem_scaledGraph D δ v

/-- In Galerkin spaces completeness follows without any spectral assumption. -/
theorem scaledGraph_complete [FiniteDimensional ℝ V] (δ : ℝ) :
    CompleteSpace (scaledGraph D δ) := by
  unfold scaledGraph
  exact FiniteDimensional.completeSpace ℝ _

/-- Both bounds of (eq:cut) for the given operator, with the regularized
velocity in the chosen test space. -/
theorem graph_cut {δ : ℝ} (hδ : 0 < δ) [CompleteSpace (scaledGraph D δ)]
    (w : V) (f : H) :
    ‖(w : H) - smoothing (scaledGraph D δ) w‖ ≤ δ * ‖D w‖ ∧
    ∃ v : V, (v : H) = smoothing (scaledGraph D δ) f ∧ ‖D v‖ ≤ δ⁻¹ * ‖f‖ := by
  refine ⟨norm_sub_smoothing_le _ hδ.le (mem_scaledGraph D δ w), ?_⟩
  obtain ⟨g, hg, hb⟩ := smoothing_mem_and_grad_le (scaledGraph D δ) hδ f
  obtain ⟨v, hv, rfl⟩ := (mem_scaledGraph_iff D hδ).mp hg
  exact ⟨v, hv, (le_inv_mul_iff₀ hδ).mpr hb⟩

end Graph

end NavierStokes.Energy
