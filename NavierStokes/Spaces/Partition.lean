module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# A finite smooth partition equal to one near a compact set

Each piece has compact *closed support* contained in the assigned open
set. The index type need not be finite, and repeated sets do not require
reindexing. This form is useful for decomposing tests and localizing
Sobolev approximations.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace NavierStokes

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K U : Set E}

/-- A compactly supported plateau, equal to one on an open neighborhood. -/
theorem smooth_plateau (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (f : E → ℝ) (V : Set E), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x, f x ∈ Icc 0 1) ∧ IsOpen V ∧ K ⊆ V ∧ (∀ x ∈ V, f x = 1) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨A,hA,hKA,hAU⟩ := exists_compact_between hK hU hKU
  obtain ⟨B,hB,hAB,hBU⟩ := exists_compact_between hA hU hAU
  obtain ⟨f,hf,df,rf⟩ := (isOpen_interior (s := B)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g,hg,dg,rg⟩ := hA.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hp (x : E) : 0 < (f+g) x := by
    have hfx := (rf (mem_range_self x)).1
    have hgx := (rg (mem_range_self x)).1
    by_cases ha : x ∈ A
    · have hn : f x ≠ 0 := by
        change x ∈ Function.support f
        rw [hf]
        exact hAB ha
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hfx hn.symm) hgx
    · have hn : g x ≠ 0 := by
        change x ∈ Function.support g
        rw [hg]
        exact ha
      exact add_pos_of_nonneg_of_pos hfx (lt_of_le_of_ne hgx hn.symm)
  have hs : tsupport (f / (f+g)) ⊆ B := by
    refine closure_minimal ?_ hB.isClosed
    intro x hx
    have hne : f x ≠ 0 := fun hz => hx (by rw [Pi.div_apply,hz,zero_div])
    change x ∈ Function.support f at hne
    rw [hf] at hne
    exact interior_subset hne
  refine ⟨f / (f + g), interior A, df.div (df.add dg) (fun x => (hp x).ne'),
    hB.of_isClosed_subset isClosed_closure hs, hs.trans hBU, ?_, isOpen_interior, hKA, ?_⟩
  · intro x
    exact ⟨div_nonneg (rf (mem_range_self x)).1 (hp x).le,
      (div_le_one (hp x)).mpr (le_add_of_nonneg_right (rg (mem_range_self x)).1)⟩
  · intro x hx
    have hz : g x = 0 := by
      by_contra h
      have hh : x ∈ Function.support g := h
      rw [hg] at hh
      exact hh (interior_subset hx)
    have hn := (hp x).ne'
    rw [Pi.add_apply,hz,add_zero] at hn
    rw [Pi.div_apply,Pi.add_apply,hz,add_zero,div_self hn]

theorem finite_smooth_partition (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hK : IsCompact K) (hcover : K ⊆ ⋃ i, U i) :
    ∃ (s : Finset ι) (χ : ι → E → ℝ) (V : Set E), IsOpen V ∧ K ⊆ V ∧
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ U i ∧
        (∀ x, χ i x ∈ Icc 0 1)) ∧ ∀ x ∈ V, ∑ i ∈ s, χ i x = 1 := by
  classical
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU hcover
  clear hcover
  refine ⟨s,?_⟩
  induction s using Finset.induction_on generalizing K with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, subset_empty_iff] at hs
    exact ⟨fun _ => 0, ∅, isOpen_empty, by simp [hs],
      fun _ => ⟨contDiff_zero_fun, .zero, by simp, fun _ => ⟨le_rfl,zero_le_one⟩⟩, by simp⟩
  | @insert i s hi ih =>
    let W := ⋃ j ∈ s, U j
    have hW : IsOpen W := isOpen_biUnion fun j _ => hU j
    have hk : K \ W ⊆ U i := by
      intro x hx
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hs hx.1)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hxj
      · exact (hx.2 (mem_iUnion₂.mpr ⟨j,hj,hxj⟩)).elim
    obtain ⟨f,V,df,hf,hfs,hfr,hV,hKV,hf1⟩ :=
      smooth_plateau (hK.diff hW) (hU i) hk
    have hrem : K \ V ⊆ W := fun x hx => by
      by_contra h
      exact hx.2 (hKV ⟨hx.1,h⟩)
    obtain ⟨χ,N,hN,hKN,hχ,hχ1⟩ := ih (hK.diff hV) hrem
    let ψ := fun j => if j = i then f else (1 - f) * χ j
    refine ⟨ψ,V ∪ N,hV.union hN,?_,?_,?_⟩
    · intro x hx
      by_cases hv : x ∈ V
      · exact Or.inl hv
      · exact Or.inr (hKN ⟨hx,hv⟩)
    · intro j
      by_cases hj : j = i
      · subst j
        simpa [ψ] using And.intro df ⟨hf,hfs,hfr⟩
      simp only [ψ, ite_eq_right hj]
      obtain ⟨dj,hj,hjs,hjr⟩ := hχ j
      refine ⟨(contDiff_const.sub df).mul dj, hj.mul_left, tsupport_mul_subset_right.trans hjs, ?_⟩
      intro x
      have hle := (hfr x).2
      exact ⟨mul_nonneg (sub_nonneg.mpr hle) (hjr x).1,
        (mul_le_of_le_one_left (hjr x).1 (sub_le_self 1 (hfr x).1)).trans (hjr x).2⟩
    · intro x hx
      have he : ∑ j ∈ s, ψ j x = (1 - f x) * ∑ j ∈ s, χ j x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hn : j ≠ i := fun e => hi (e ▸ hj)
        simp [ψ,hn]
      rw [Finset.sum_insert hi, he, show ψ i x = f x by simp [ψ]]
      rcases hx with hx|hx
      · simp [hf1 x hx]
      · rw [hχ1 x hx]
        ring

end NavierStokes
