module

public import NavierStokes.Stress.LineProfile
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (s : BoxSystem E (Fin 2))

theorem profile_point :
    ∃ y ∈ Icc (s.w 1).lo (s.w 1).hi, ev y (s.w 1).χ ≠ 0 := by
  let w := s.w 1
  have h : ∃ y, ev y w.χ ≠ 0 := by
    by_contra! hz
    have hm := w.unit
    simp [hz] at hm
  obtain ⟨y,hy⟩ := h
  exact ⟨y,Ioo_subset_Icc_self (w.supp (subset_tsupport _ hy)),hy⟩

theorem flat_support {l : Smooth E} (hl : Flat (s.a.axis 1) l)
    (hs : Supported s.K (l*profile s)) {x : E} (hx : ev x l ≠ 0)
    {y : ℝ} (hy : y ∈ Icc (s.w 1).lo (s.w 1).hi) : (s.a.axis 1).replace x y ∈ s.K := by
  obtain ⟨u,_,hu⟩ := profile_point s
  have he : ev ((s.a.axis 1).replace x u) (l*profile s) ≠ 0 := by
    rw [map_mul,hl,profile,BoxAxis.ev_bump,BoxAxis.coord_replace]
    exact mul_ne_zero hx hu
  have h := (s.fits 1).segment _ (hs (subset_tsupport _ he)) _ hy
  rwa [BoxAxis.replace_replace] at h

theorem flat_mul {l : Smooth E} (hl : Flat (s.a.axis 1) l)
    (hs : Supported s.K (l*profile s)) {V : Smooth E} (hv : Supported (slab s) V) :
    Supported s.K (l*V) := by
  apply supported_of_off (s.fits 1).closed
  intro x hx
  rw [map_mul]
  by_cases he : ev x l = 0
  · rw [he,zero_mul]
  have hh : x ∉ slab s := fun h => hx (by
    simpa using flat_support s hl hs he (y := (s.a.axis 1).coord x) h)
  rw [hv.off x hh,mul_zero]

variable [FiniteDimensional ℝ E]

theorem transverse_cutoff {U : Set E} (hc : IsCompact s.K) (ho : IsOpen U) (hs : s.K ⊆ U)
    {l : Smooth E} (hl : Flat (s.a.axis 1) l) (h : Supported s.K (l*profile s)) :
    ∃ (K : Set E) (k : Smooth E), IsCompact K ∧ s.K ⊆ K ∧ K ⊆ U ∧
      Flat (s.a.axis 1) k ∧ l*k = l ∧ ∀ V, Supported (slab s) V → Supported K (k*V) := by
  let p := s.a.axis 1
  let J := Icc (s.w 1).lo (s.w 1).hi
  let F := fun z : E × ℝ => p.replace z.1 z.2
  have hF : Continuous F := by unfold F BoxAxis.replace; fun_prop
  have hJ : IsCompact J := isCompact_Icc
  have he : s.K ×ˢ J ⊆ F ⁻¹' U := fun z hz => hs ((s.fits 1).segment z.1 hz.1 z.2 hz.2)
  obtain ⟨O,W,hO,_,hK,hW,hsub⟩ := generalized_tube_lemma hc hJ (ho.preimage hF) he
  obtain ⟨T,hT,_,ht,β,hβ,hb⟩ := Smooth.cutoff hc hO hK
  let y := (s.w 1).lo
  have hy : y ∈ J := ⟨le_rfl,(s.w 1).lt.le⟩
  let k : Smooth E := ⟨fun x => β.val (p.replace x y),
    (regular β).comp (g := β.val) (f := fun x => p.replace x y) (by
      unfold BoxAxis.replace;fun_prop)⟩
  have hT' : IsCompact (F '' (T ×ˢ J)) := (hT.prod hJ).image hF
  refine ⟨s.K ∪ F '' (T ×ˢ J),k,hc.union hT',subset_union_left,
    union_subset hs (image_subset_iff.mpr ((prod_mono ht hW).trans hsub)),?_,?_,?_⟩
  · intro x u
    change β.val (p.replace (p.replace x u) y) = β.val (p.replace x y)
    rw [BoxAxis.replace_replace]
  · apply Smooth.ext
    intro x
    rw [map_mul]
    by_cases hx : ev x l = 0
    · rw [hx,zero_mul]
    have hh : ev x k = 1 := hb _ (flat_support s hl h hx hy)
    rw [hh,mul_one]
  intro V hv
  apply supported_of_off (hc.union hT').isClosed
  intro x hx
  rw [map_mul]
  by_cases hsl : x ∈ slab s
  · have hout : p.replace x y ∉ T := by
      intro hin
      exact hx (Or.inr ⟨(p.replace x y,p.coord x),⟨hin,hsl⟩,by simp [F]⟩)
    have hk : ev x k = 0 := hβ.off _ hout
    rw [hk,zero_mul]
  rw [hv.off x hsl,mul_zero]

end
end NavierStokes.Stress.Line
