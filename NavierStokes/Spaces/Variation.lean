module

public import NavierStokes.Spaces.VGraph
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The physical test space V, its dual and approximation by spatial loads

The norm on V includes the L² norm and the complete derivative tuple.
The injection into L² is continuous and one-to-one. Its adjoint therefore
has dense range, independently of the unresolved identification of the
L² closure of V. This replaces smooth-tensor approximation for the fixed
forcing in the terminal trace switch.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace InnerProductSpace

namespace NavierStokes.Domain
noncomputable section

variable {d : ℕ} (D : Domain d)

/-- Forget the gradients while keeping the L² class. -/
def VEmbed : D.VGraph →L[ℝ] D.Velocity :=
  (WithLp.fstL 2 ℝ D.Velocity (D.Derivs (Point d))).comp D.VGraph.subtypeL

@[simp] theorem VEmbed_apply (u : D.VGraph) : D.VEmbed u = u.val.fst := rfl

theorem VEmbed_mem (u : D.VGraph) : D.VEmbed u ∈ D.V :=
  ((D.mem_VGraph_iff _).mp u.property).1

theorem VEmbed_hasGrad (u : D.VGraph) : D.HasGrad (D.VEmbed u) u.val.snd :=
  ((D.mem_VGraph_iff _).mp u.property).2

theorem VEmbed_injective : Function.Injective D.VEmbed := by
  intro u v e
  exact D.VGraphEquiv.symm.injective (Subtype.ext e)

theorem range_VEmbed : range D.VEmbed = D.V := by
  refine Subset.antisymm (range_subset_iff.mpr D.VEmbed_mem) ?_
  exact fun u hu => ⟨D.VGraphEquiv ⟨u,hu⟩,rfl⟩

theorem VEmbed_norm_le (u : D.VGraph) : ‖D.VEmbed u‖ ≤ ‖u‖ :=
  WithLp.norm_fst_le D.Velocity u.val

theorem VEmbed_opNorm_le : ‖D.VEmbed‖ ≤ 1 :=
  D.VEmbed.opNorm_le_bound zero_le_one fun u => by rw [one_mul]; exact D.VEmbed_norm_le u

/-- Numerical H¹ norm on V. Off V the fallback is the bulk norm, and the
H¹ interpretation is used only with an explicit proof of membership. -/
def VNorm (u : D.Velocity) : ℝ := by
  classical
  exact if h : u ∈ D.V then ‖D.VGraphEquiv ⟨u,h⟩‖ else ‖u‖

theorem VNorm_of_mem {u : D.Velocity} (hu : u ∈ D.V) :
    D.VNorm u = ‖D.VGraphEquiv ⟨u,hu⟩‖ := by
  simp only [VNorm, dite_eq_left hu]

theorem VNorm_embed (u : D.VGraph) : D.VNorm (D.VEmbed u) = ‖u‖ := by
  rw [D.VNorm_of_mem (D.VEmbed_mem u)]
  exact congrArg norm (D.VGraphEquiv.apply_symm_apply u)

theorem norm_le_VNorm (u : D.Velocity) : ‖u‖ ≤ D.VNorm u := by
  by_cases hu : u ∈ D.V
  · rw [D.VNorm_of_mem hu]
    exact D.VEmbed_norm_le (D.VGraphEquiv ⟨u,hu⟩)
  · simp [VNorm, hu]

theorem smallH1_iff_VNorm {u : D.Velocity} (hu : u ∈ D.V) {η : ℝ} :
    D.SmallH1 u η ↔ D.VNorm u < η := by
  rw [D.VNorm_of_mem hu]
  exact D.smallH1_iff_VGraph_norm ⟨u,hu⟩ η

/-- A general forcing bounded with respect to the test H¹ norm. -/
abbrev VDual := StrongDual ℝ D.VGraph

/-- Hilbert adjoint of the injection into the bulk space. -/
def VAdjoint : D.Velocity →L[ℝ] D.VGraph :=
  ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := D.VGraph) (F := D.Velocity) D.VEmbed

/-- Inclusion of bulk forces as functionals on divergence-free tests. -/
def load (f : D.Velocity) : D.VDual :=
  InnerProductSpace.toDual ℝ D.VGraph (D.VAdjoint f)

theorem load_apply (f : D.Velocity) (u : D.VGraph) : D.load f u = ⟪f,D.VEmbed u⟫ := by
  rw [load, VAdjoint, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

theorem VEmbed_adjoint_dense : DenseRange D.VAdjoint := by
  have hk : LinearMap.ker D.VEmbed.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr D.VEmbed_injective
  have he : (LinearMap.range D.VAdjoint.toLinearMap).topologicalClosure = ⊤ := by
    rw [VAdjoint, ← ContinuousLinearMap.orthogonal_ker (𝕜 := ℝ) (E := D.VGraph)
      (F := D.Velocity) D.VEmbed, hk]
    simp
  intro y
  change y ∈ (LinearMap.range D.VAdjoint.toLinearMap).topologicalClosure
  rw [he]
  exact Submodule.mem_top

theorem load_approx (F : D.VDual) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ f : D.Velocity, ‖F - D.load f‖ < ξ := by
  let A := InnerProductSpace.toDual ℝ D.VGraph
  obtain ⟨f,hf⟩ := D.VEmbed_adjoint_dense.exists_dist_lt (A.symm F) hξ
  refine ⟨f, ?_⟩
  rw [← A.isometry.dist_eq, A.apply_symm_apply, dist_eq_norm] at hf
  exact hf

/-- The uncontrolled size of the L² part multiplies the L² norm of the
test, and the small part multiplies its full H¹ norm. -/
theorem load_estimate {F : D.VDual} {f : D.Velocity} {ξ : ℝ}
    (h : ‖F - D.load f‖ ≤ ξ) (u : D.VGraph) :
    |F u| ≤ ξ * ‖u‖ + ‖f‖ * ‖D.VEmbed u‖ := by
  have he := (F - D.load f).le_of_opNorm_le h u
  have hf := abs_real_inner_le_norm f (D.VEmbed u)
  rw [← D.load_apply] at hf
  rw [Real.norm_eq_abs, sub_apply] at he
  have hh := abs_add_le (F u - D.load f u) (D.load f u)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add he hf)

end
end NavierStokes.Domain
