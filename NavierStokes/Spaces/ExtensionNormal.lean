module

public import NavierStokes.Spaces.Surface
public import NavierStokes.Spaces.Partition

/-!
# Smooth extension of the unit normal

Only the prescribed values on the wall enter the construction.
The original normal may be unspecified in the bulk.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_wall_extension (D : Domain d) {f : Point d → E}
    (h : ∀ x ∈ frontier D.carrier, ∃ (V : Set (Point d)) (F : Point d → E),
      IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ ∞ F V ∧ EqOn f F (V ∩ frontier D.carrier)) :
    ∃ F : Point d → E, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ EqOn f F (frontier D.carrier) := by
  classical
  choose U G ho hx hg he using fun x : frontier D.carrier => h x x.property
  have hcov : frontier D.carrier ⊆ ⋃ i, U i := fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩
  obtain ⟨s,χ,V,_,hKV,hχ,hs⟩ := finite_smooth_partition U ho D.compact_boundary hcov
  have H (i) : ContDiff ℝ ∞ (χ i • G i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx' : x ∈ tsupport (χ i)
    · exact (hχ i).1.contDiffAt.smul ((hg i).contDiffAt ((ho i).mem_nhds ((hχ i).2.2.1 hx')))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      rw [Pi.smul_apply',image_eq_zero_of_notMem_tsupport hy,zero_smul]
  refine ⟨∑ i ∈ s, χ i • G i,?_,?_,?_⟩
  · simpa only [← Finset.sum_apply] using
      (ContDiff.sum (s := s) (f := fun i => χ i • G i) fun i _ => H i)
  · suffices ∀ t : Finset (frontier D.carrier), HasCompactSupport (∑ i ∈ t, χ i • G i)
      from this s
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | @insert i t hi ht =>
      rw [Finset.sum_insert hi]
      exact (HasCompactSupport.smul_right (hχ i).2.1).add ht
  · intro x hx'
    rw [Finset.sum_apply]
    calc
      f x = ∑ i ∈ s, χ i x • f x := by rw [← Finset.sum_smul, hs x (hKV hx'),one_smul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : x ∈ tsupport (χ i)
        · exact congrArg (χ i x • ·) (he i ⟨(hχ i).2.2.1 hi,hx'⟩)
        · simp [image_eq_zero_of_notMem_tsupport hi]

theorem normal_extension_exists (D : Domain d) :
    ∃ F : Point d → Point d, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      EqOn D.normal F (frontier D.carrier) :=
  D.smooth_wall_extension fun _ hx => local_normal hx

def normalExtension (D : Domain d) : Point d → Point d := D.normal_extension_exists.choose

theorem normalExtension_smooth (D : Domain d) : ContDiff ℝ ∞ D.normalExtension :=
  D.normal_extension_exists.choose_spec.1

theorem normalExtension_compact (D : Domain d) : HasCompactSupport D.normalExtension :=
  D.normal_extension_exists.choose_spec.2.1

theorem normalExtension_eq (D : Domain d) :
    EqOn D.normalExtension D.normal (frontier D.carrier) :=
  D.normal_extension_exists.choose_spec.2.2.symm

end NavierStokes.Domain
