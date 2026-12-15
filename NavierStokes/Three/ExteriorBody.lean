module

public import NavierStokes.Three.ExteriorAmplitude
public import NavierStokes.Three.ProfileScale
public import NavierStokes.Three.Fixed
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


open Linear Linear.Smoothing Stress.Smooth Stress.Line

namespace Exterior

variable [Fintype ι] (M : Exterior D Q ι) (T : D.TubeWidth)


def patch (δ : ℝ) (α : ι → Smooth ℝ) (f : Body) : Body :=
  fun j => δ • f j + ∑ i, Line.amplitude (α i) (contDiff_euclidean.mp (M.mean_spec T δ i).1 j)

theorem patch_eq (δ : ℝ) (α : ι → Smooth ℝ) (f : Body) (t : ℝ) (x : Point 3) :
    assemble (M.patch T δ α f) t x =
      δ • assemble f t x + ∑ i, (α i).val t ^ 2 • M.mean T δ i x := by
  ext j
  simp only [assemble,atTime,WithLp.ofLp_toLp,WithLp.ofLp_add,WithLp.ofLp_sum,
    WithLp.ofLp_smul,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [patch,map_add,map_sum,map_smul]
  rfl

theorem patch_balance (δ : ℝ) (α : ι → Smooth ℝ) (f : Body) :
    M.Balance T α δ (δ • f) (M.patch T δ α f) := by
  intro t x
  rw [patch_eq]
  congr 1

theorem patch_moment (δ : ℝ) (α : ι → Smooth ℝ) (f : Body) (t : ℝ)
    (h : (∑ i, (α i).val t ^ 2 • M.profileMoment T δ i) = -(δ • Rotation.moment D f t))
    (p : Point 3) : Rotation.moment D (M.patch T δ α f) t p = 0 := by
  have ha := moment_integrable D _ (assemble_slice f t).continuous.continuousOn p
  have hb (i : ι) := (moment_integrable D _
    (M.mean_spec T δ i).1.continuous.continuousOn p).const_mul ((α i).val t ^ 2)
  have hs := integrable_finsetSum Finset.univ (fun i _ => hb i)
  rw [Rotation.moment_apply]
  simp only [M.patch_eq,inner_add_left,sum_inner,real_inner_smul_left]
  rw [integral_add (ha.const_mul δ) hs,integral_finsetSum _ (fun i _ => hb i)]
  have he := DFunLike.congr_fun h p
  simp only [sum_apply,smul_apply,smul_eq_mul,neg_apply] at he
  simp only [integral_const_mul,M.mean_moment,he,Rotation.moment_apply,add_neg_cancel]

def footprint (i : ι) : Set (Point 3) :=
  (tsupport (M.primary (i,false)) ∪ tsupport (M.primary (i,true))) ∪
    tsupport ((M.mode i).force T (M.n i))

omit [Fintype ι] in
theorem footprint_spec (i : ι) :
    IsCompact (M.footprint T i) ∧ M.footprint T i ⊆ Q ∧
      ∀ δ, tsupport (M.mean T δ i) ⊆ M.footprint T i := by
  obtain ⟨_,ha,ha'⟩ := M.primary_spec (i,false)
  obtain ⟨_,hb,hb'⟩ := M.primary_spec (i,true)
  obtain ⟨_,hc,hc'⟩ := (M.mode i).force_spec T (M.n i)
  refine ⟨(ha.union hb).union hc,union_subset (union_subset ha' hb') hc',?_⟩
  intro δ
  exact (tsupport_add _ _).trans (union_subset_union (tsupport_add _ _)
    (tsupport_smul_subset_right (fun _ => δ) _))

theorem patch_support {I : Set ℝ} {K : Set (Point 3)} (hi : IsCompact I) (hk : IsCompact K)
    (δ : ℝ) {α : ι → Smooth ℝ} (ha : ∀ i, Supported I (α i))
    {f : Body} (hf : ∀ j, Supported (I ×ˢ K) (f j)) (j : Fin 3) :
    Supported (I ×ˢ (K ∪ ⋃ i, M.footprint T i)) (M.patch T δ α f j) := by
  have hJ := hk.union (isCompact_iUnion (fun i => (M.footprint_spec T i).1))
  apply supported_of_off (hi.isClosed.prod hJ.isClosed)
  rintro ⟨t,x⟩ hx
  have hz := (hf j).off (t,x) (fun h => hx ⟨h.1,Or.inl h.2⟩)
  rw [patch,map_add,map_smul,hz,smul_zero,zero_add,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change ev t (α i) ^ 2 * (M.mean T δ i x) j = 0
  by_cases ht : t ∈ I
  · have hu : M.mean T δ i x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx ⟨ht,Or.inr (mem_iUnion.mpr ⟨i,(M.footprint_spec T i).2.2 δ h⟩)⟩)
    simp [hu]
  simp [(ha i).off _ ht]

end Exterior

end NavierStokes.Three
