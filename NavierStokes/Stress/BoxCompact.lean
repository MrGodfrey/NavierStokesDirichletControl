module

public import NavierStokes.Stress.BoxSlice

/-!
# Fitting a compact support into a smaller closed product

The spatial control region is an arbitrary open Cartesian box. The
projected support in time is left unchanged by the primitive construction.
-/

@[expose] public section

namespace NavierStokes.Stress.BoxVolume

noncomputable section

open Smooth Set MeasureTheory

variable {d : ℕ}

/-- Open box with lower and upper corners given in standard coordinates. -/
def region (a b : Fin d → ℝ) : Set (Space d) :=
  {x | ∀ i, x i ∈ Ioo (a i) (b i)}

theorem open_region (a b : Fin d → ℝ) : IsOpen (region a b) := by
  have h : region a b = ⋂ i, (EuclideanSpace.proj i) ⁻¹' Ioo (a i) (b i) := by
    ext x
    rw [mem_iInter]
    rfl
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

theorem enclose {a b : ℝ} (hab : a < b) {K : Set ℝ} (hc : IsCompact K)
    (hs : K ⊆ Ioo a b) : ∃ w : BoxWindow, K ⊆ Icc w.lo w.hi ∧ Icc w.lo w.hi ⊆ Ioo a b := by
  obtain ⟨x, ax, xb⟩ := exists_between hab
  have ht : insert x K ⊆ Ioo a b := insert_subset ⟨ax,xb⟩ hs
  have hn : (insert x K).Nonempty := ⟨x, mem_insert _ _⟩
  obtain ⟨m, hm⟩ := (hc.insert x).exists_isLeast hn
  obtain ⟨M, hM⟩ := (hc.insert x).exists_isGreatest hn
  obtain ⟨l, al, lm⟩ := exists_between (ht hm.1).1
  obtain ⟨r, Mr, rb⟩ := exists_between (ht hM.1).2
  obtain ⟨w, hl, hr⟩ := BoxWindow.exists_window (lm.trans (lt_of_le_of_lt (hm.2 hM.1) Mr))
  refine ⟨w, ?_⟩
  rw [hl, hr]
  exact ⟨fun y hy => ⟨lm.le.trans (hm.2 (mem_insert_of_mem _ hy)),
    (hM.2 (mem_insert_of_mem _ hy)).trans Mr.le⟩,
    fun _ hy => ⟨lt_of_lt_of_le al hy.1, lt_of_le_of_lt hy.2 rb⟩⟩

theorem fit_support {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {I : Set ℝ} {K : Set (SpaceTime d)} (hK : IsCompact K) (hs : K ⊆ I ×ˢ region a b) :
    ∃ (w : Fin d → BoxWindow) (S : Set ℝ) (hc : IsCompact S),
      K ⊆ (system w S hc.isClosed).K ∧ (system w S hc.isClosed).K ⊆ I ×ˢ region a b := by
  have h (i : Fin d) := enclose (hab i) (hK.image ((spatialAxes d).coord i).continuous)
    (by rintro _ ⟨x,hx,rfl⟩; exact (hs hx).2 i)
  choose w hw hw' using h
  refine ⟨w, Prod.fst '' K, hK.image continuous_fst, ?_, ?_⟩
  · intro x hx
    exact (mem_system w _ x).mpr ⟨⟨x, hx, rfl⟩, fun i => hw i ⟨x, hx, rfl⟩⟩
  · intro x hx
    obtain ⟨⟨y, hy, hxy⟩, hi⟩ := (mem_system w _ x).mp hx
    exact ⟨hxy ▸ (hs hy).1, fun i => hw' i (hi i)⟩

theorem common_support {ι : Type*} [Finite ι] {g : ι → Smooth (SpaceTime d)}
    {U : Set (SpaceTime d)} (hc : ∀ i, HasCompactSupport (g i).val)
    (hg : ∀ i, Supported U (g i)) :
    ∃ K : Set (SpaceTime d), IsCompact K ∧ K ⊆ U ∧ ∀ i, Supported K (g i) :=
  ⟨⋃ i, tsupport (g i).val, isCompact_iUnion hc, iUnion_subset hg,
    fun i => subset_iUnion (fun j => tsupport (g j).val) i⟩

theorem integral_region {I : Set ℝ} {Q G : Set (Space d)} (hQ : Q ⊆ G)
    {f : Smooth (SpaceTime d)} (hf : Supported (I ×ˢ Q) f) (t : ℝ) :
    (∫ y in G, ev (t,y) f) = ∫ y : Space d, ev (t,y) f :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy =>
    hf.off _ (fun h => hy (hQ h.2))

theorem extend_zero {I : Set ℝ} {Q G : Set (Space d)} (hQ : Q ⊆ G)
    {f : Smooth (SpaceTime d)} (hf : Supported (I ×ˢ Q) f)
    (h : ∀ t ∈ I, (∫ y in G, ev (t,y) f) = 0) (t : ℝ) :
    (∫ y : Space d, ev (t,y) f) = 0 := by
  by_cases ht : t ∈ I
  · rw [← integral_region hQ hf, h t ht]
  · have off (y : Space d) : ev (t,y) f = 0 := hf.off _ (fun h => ht h.1)
    simp only [off, integral_zero]

end
end NavierStokes.Stress.BoxVolume
