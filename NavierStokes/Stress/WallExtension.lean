module

public import NavierStokes.Stress.WallCone

/-!
# Realizing the wall test as the trace of an ambient smooth function

The projection of the ambient gradient is independent of the auxiliary
cutoff. On the graph, the ambient function agrees locally with a horizontal
extension. At all remaining boundary points it vanishes locally.
-/

@[expose] public section

namespace NavierStokes.Stress.External

noncomputable section

open Set Topology HarmonicJet
open scoped ContDiff RealInnerProductSpace

variable {D : Domain 3}

def projectXY : Point 3 →L[ℝ] Plane :=
  (EuclideanSpace.proj 0).smulRight (axis 0) + (EuclideanSpace.proj 1).smulRight (axis 1)

theorem projectXY_val (y : Boundary D) : projectXY y.val = xy y := rfl

theorem horizontal_inner (L : Plane →L[ℝ] ℝ) (v : Point 3) :
    ⟪horizontal L, v⟫ = L (projectXY v) := by
  rw [horizontal, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change _ = L (v 0 • axis 0 + v 1 • axis 1)
  simp [axis, EuclideanSpace.inner_single_left, mul_comm]

theorem gradient_horizontal {ψ : Scalar} (y : Point 3) (h : DifferentiableAt ℝ ψ (projectXY y)) :
    gradient (ψ ∘ projectXY) y = horizontal (fderiv ℝ ψ (projectXY y)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, horizontal_inner, fderiv_comp y h projectXY.differentiableAt,
    projectXY.fderiv]
  rfl

theorem tangentPart_orthogonal (y : Boundary D) (v : Point 3) :
    ⟪D.normal y.val, tangentPart (D.normal y.val) v⟫ = 0 := by
  rw [tangentPart, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    D.normal_unit y.property]
  simp

theorem tangentPart_pair {n v : Point 3} (hn : ⟪n,v⟫ = 0) (w : Point 3) :
    ⟪tangentPart n w, v⟫ = ⟪w,v⟫ := by
  rw [tangentPart, inner_sub_left, real_inner_smul_left, hn, mul_zero, sub_zero]

namespace WallPatch

variable (P : WallPatch D)

theorem normalTrace_deriv {d : Scalar} {x : Plane} (hx : x ∈ P.U)
    (hd : DifferentiableAt ℝ d x) :
    normalTrace (P.component 0) (P.component 1) d x =
      ⟪gradient (d ∘ projectXY) (P.graph x).val, D.normal (P.graph x).val⟫ := by
  have he : projectXY (P.graph x).val = x := P.proj x hx
  rw [gradient_horizontal _ (he.symm ▸ hd : DifferentiableAt ℝ d (projectXY (P.graph x).val)),
    he, horizontal_inner, normalTrace_eq_inner, inner_gradient_left]
  rfl

theorem ambient_extension {ψ : Scalar} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ P.U) :
    ∃ F : Point 3 → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ x ∈ P.U, F (P.graph x).val = ψ x) ∧
      (∀ y : Boundary D, y ∉ P.graph '' P.U → y.val ∉ tsupport F) ∧
      ∀ y : Boundary D, P.grad ψ h hc ht y = tangentPart (D.normal y.val) (gradient F y.val) := by
  obtain ⟨V, ho, he⟩ := isOpen_induced_iff.mp P.open_image
  let K := Subtype.val '' (P.graph '' tsupport ψ)
  have hk : IsCompact K := ((show IsCompact (tsupport ψ) from hc).image_of_continuousOn
    (P.cont.mono ht)).image continuous_subtype_val
  have hkv : K ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    change y ∈ Subtype.val ⁻¹' V
    rw [he]
    exact image_mono ht hy
  obtain ⟨B, hb, hkb, hbv⟩ := exists_compact_between hk ho hkv
  obtain ⟨T, hT, _, htv, χ, hχ, hone⟩ := Smooth.cutoff hb ho hbv
  let F := χ.val * (ψ ∘ projectXY)
  have hs : tsupport F ⊆ T := tsupport_mul_subset_left.trans hχ
  have heq (x) (hx : x ∈ P.U) : F =ᶠ[𝓝 (P.graph x).val] ψ ∘ projectXY := by
    by_cases hm : x ∈ tsupport ψ
    · have hi : (P.graph x).val ∈ interior B :=
        hkb (mem_image_of_mem _ (mem_image_of_mem _ hm))
      filter_upwards [isOpen_interior.mem_nhds hi] with y hy
      have h1 : χ.val y = 1 := hone y (interior_subset hy)
      exact (congrArg (· * ψ (projectXY y)) h1).trans (one_mul _)
    · have ho' : projectXY (P.graph x).val ∉ tsupport ψ := by
        rw [projectXY_val, P.proj x hx]
        exact hm
      filter_upwards [projectXY.continuous.continuousAt
        (notMem_tsupport_iff_eventuallyEq.mp ho')] with y hy
      change ψ (projectXY y) = 0 at hy
      change χ.val y * ψ (projectXY y) = ψ (projectXY y)
      rw [hy, mul_zero]
  have hoff (y : Boundary D) (hy : y ∉ P.graph '' P.U) : y.val ∉ tsupport F := by
    rw [← he] at hy
    exact fun hm => hy (htv (hs hm))
  refine ⟨F, (Smooth.regular χ).mul (h.comp projectXY.contDiff),
    hT.of_isClosed_subset (isClosed_tsupport _) hs, ?_, hoff, ?_⟩
  · intro x hx
    rw [(heq x hx).eq_of_nhds, Function.comp_apply, projectXY_val, P.proj x hx]
  intro y
  change P.lift ψ y = _
  by_cases hy : y ∈ P.graph '' P.U
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [P.lift_on x hx, (heq x hx).gradient_eq,
      gradient_horizontal _ (h.differentiable (by simp) _), projectXY_val, P.proj x hx]
  · rw [lift, indicator_of_notMem hy, (notMem_tsupport_iff_eventuallyEq.mp (hoff y hy)).gradient_eq]
    simp [tangentPart, gradient]

/-- A compactly supported ambient realization of the approximable trace.
Its tangential derivative is the uniform limit of realizable gradients. -/
theorem ambient_approximable {A : Type*} [AddCommGroup A] [Module ℝ A]
    (T : A →ₗ[ℝ] WallGradient (Boundary D)) (hn : P.SmoothNormal)
    (hl : P.LocalRepresentation T) :
    ∃ (F : Point 3 → ℝ) (g : WallGradient (Boundary D)), ContDiff ℝ ∞ F ∧
      HasCompactSupport F ∧ (∃ x ∈ P.U, F (P.graph x).val ≠ 0) ∧
      (∀ y : Boundary D, y ∉ P.graph '' P.U → y.val ∉ tsupport F) ∧
      (∀ y : Boundary D, g y = tangentPart (D.normal y.val) (gradient F y.val)) ∧
      g ∈ closure (Set.range T) ∧
      ∀ k : C(Boundary D, ℝ), (∀ x ∈ P.U, 0 < k (P.graph x)) → wallMoment (area D) k g < 0 := by
  obtain ⟨ψ, h, hc, ht, nz, hcl⟩ := P.approximable_trace T hn hl
  obtain ⟨F, hf, hf', he, hoff, hg⟩ := P.ambient_extension h hc ht
  refine ⟨F, P.grad ψ h hc ht, hf, hf', ?_, hoff, hg, hcl,
    fun k hk => P.grad_neg k hk h hc ht nz⟩
  obtain ⟨x, hx, hn'⟩ := nz
  exact ⟨x, hx, (he x hx).symm ▸ hn'⟩

end WallPatch
end
end NavierStokes.Stress.External
