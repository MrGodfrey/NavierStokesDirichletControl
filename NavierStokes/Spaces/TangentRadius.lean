module

public import NavierStokes.Spaces.ExtensionNormal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A smooth global function with prescribed first jet on the wall

The function need not be a signed distance. Interior zeros are permitted.
-/

@[expose] public section

open Set Filter InnerProductSpace
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

private theorem local_radius (x : frontier D.carrier) :
    ∃ (V : Set (Point d)) (F : Point d → ℝ), IsOpen V ∧ x.val ∈ V ∧
      ContDiffOn ℝ ∞ F V ∧ ∀ y ∈ V ∩ frontier D.carrier, F y = 0 ∧
        ∀ v, fderiv ℝ F y v = ⟪D.normal y,v⟫ := by
  obtain ⟨U,ρ,ho,hU,hs,_,hb⟩ := D.charts x x.property
  let V := U ∩ {y | gradient ρ y ≠ 0}
  have hg (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ (gradient ρ) y :=
    (toDual ℝ (Point d)).symm.contDiff.contDiffAt.comp y
      ((hs.contDiffAt (ho.mem_nhds hy)).fderiv_right (m := ∞) (by simp))
  have hn (y) (hy : y ∈ V) : ContDiffAt ℝ ∞ (fun z => ‖gradient ρ z‖⁻¹) y :=
    ((hg y hy.1).norm ℝ hy.2).inv (norm_ne_zero_iff.mpr hy.2)
  refine ⟨V, fun y => ‖gradient ρ y‖⁻¹ * ρ y, ?_, ⟨hU,(hb x ⟨hU,x.property⟩).2.1⟩,
    fun y hy => ((hn y hy).mul (hs.contDiffAt (ho.mem_nhds hy.1))).contDiffWithinAt, ?_⟩
  · refine isOpen_iff_mem_nhds.mpr fun y hy => inter_mem (ho.mem_nhds hy.1) ?_
    exact (hg y hy.1).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hy.2)
  intro y hy
  obtain ⟨hz,_,he⟩ := hb y ⟨hy.1.1,hy.2⟩
  refine ⟨by simp [hz],fun v => ?_⟩
  rw [fderiv_fun_mul ((hn y hy.1).differentiableAt (by simp))
    ((hs.contDiffAt (ho.mem_nhds hy.1.1)).differentiableAt (by simp)), hz, he,
    real_inner_smul_left, inner_gradient_left]
  simp

theorem radius_exists :
    ∃ ρ : Point d → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      ∀ x ∈ frontier D.carrier, ρ x = 0 ∧ ∀ v, fderiv ℝ ρ x v = ⟪D.normal x,v⟫ := by
  classical
  choose U G ho hx hg he using D.local_radius
  have hcov : frontier D.carrier ⊆ ⋃ i, U i := fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩
  obtain ⟨s,χ,V,_,hKV,hχ,hs⟩ := finite_smooth_partition U ho D.compact_boundary hcov
  let f i x := χ i x * G i x
  have h0 i x (h : x ∉ tsupport (χ i)) : f i =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    simp [f,image_eq_zero_of_notMem_tsupport hy]
  have H i : ContDiff ℝ ∞ (f i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hz : x ∈ tsupport (χ i)
    · exact (hχ i).1.contDiffAt.mul ((hg i).contDiffAt ((ho i).mem_nhds ((hχ i).2.2.1 hz)))
    · exact contDiffAt_const.congr_of_eventuallyEq (h0 i x hz)
  refine ⟨fun x => ∑ i ∈ s, f i x, ContDiff.sum (f := f) fun i _ => H i, ?_, ?_⟩
  · suffices ∀ t : Finset (frontier D.carrier), HasCompactSupport (fun x => ∑ i ∈ t, f i x)
      from this s
    intro t
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .zero
    | @insert i t hi ht =>
      simp only [Finset.sum_insert hi]
      exact (HasCompactSupport.mul_right (hχ i).2.1).add ht
  intro x hx'
  constructor
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hz : x ∈ tsupport (χ i)
    · simp [f,(he i x ⟨(hχ i).2.2.1 hz,hx'⟩).1]
    · exact (h0 i x hz).eq_of_nhds
  intro v
  rw [fderiv_fun_sum (fun i _ => (H i).differentiable (by simp) x),
    sum_apply]
  calc
    _ = ∑ i ∈ s, χ i x * ⟪D.normal x,v⟫ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hz : x ∈ tsupport (χ i)
      · have hu := (hχ i).2.2.1 hz
        obtain ⟨hz',hd⟩ := he i x ⟨hu,hx'⟩
        unfold f
        rw [fderiv_fun_mul ((hχ i).1.differentiable (by simp) x)
          (((hg i).contDiffAt ((ho i).mem_nhds hu)).differentiableAt (by simp)),hz']
        simp [hd]
      · rw [(h0 i x hz).fderiv_eq, image_eq_zero_of_notMem_tsupport hz]
        simp
    _ = _ := by rw [← Finset.sum_mul,hs x (hKV hx'),one_mul]

end NavierStokes.Domain
