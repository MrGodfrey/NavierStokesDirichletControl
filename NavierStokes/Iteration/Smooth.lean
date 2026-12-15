module

public import NavierStokes.Iteration.Steps
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.Algebra.Support

/-!
# Smooth gluing of the controls in `lem:sum`

Functions on the open time slabs are represented by ambient functions,
with arbitrary values elsewhere. Each has an individual gap at both ends.
No uniform lower bound on these gaps is needed. The eventual derivative
bounds imply smoothness even at the accumulation time.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.Iteration

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extension by zero across the boundary of an open set preserves smoothness
and the derivative bounds when the nonzero locus lies in a closed subset
of the open set. -/
theorem smooth_zero_extend {U A : Set E} (hU : IsOpen U) (hA : IsClosed A) (hAU : A ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (hs : ∀ x ∈ U, f x ≠ 0 → x ∈ A)
    {m : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ k ≤ m, ∀ x ∈ U, ‖iteratedFDeriv ℝ k f x‖ ≤ b) :
    ContDiff ℝ ∞ (U.indicator f) ∧
    ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (U.indicator f) x‖ ≤ b := by
  have inside (x : E) (hx : x ∈ U) : U.indicator f =ᶠ[𝓝 x] f := by
    filter_upwards [hU.mem_nhds hx] with y hy using indicator_of_mem hy _
  have outside (x : E) (hx : x ∉ U) : U.indicator f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hA.isOpen_compl.mem_nhds (show x ∈ Aᶜ from fun h => hx (hAU h))] with y hy
    by_cases hyU : y ∈ U
    · rw [indicator_of_mem hyU]
      exact Classical.byContradiction fun h => hy (hs y hyU h)
    · exact indicator_of_notMem hyU _
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (hf.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq (inside x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (outside x hx)
  · intro k hk x
    by_cases hx : x ∈ U
    · rw [((inside x hx).iteratedFDeriv ℝ k).eq_of_nhds]
      exact hd k hk x hx
    · rw [((outside x hx).iteratedFDeriv ℝ k).eq_of_nhds]
      cases k with
      | zero => simpa only [norm_iteratedFDeriv_zero, norm_zero] using hb
      | succ k => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hb

namespace Schedule

variable {L : ℝ} {p C : ℕ → ℝ} (s : Schedule L p C) [CompleteSpace F]

/-- A summable bound for a growing number of derivatives suffices. -/
theorem smooth_series {f : ℕ → E → F} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hd : ∀ j k, k ≤ s.m j → ∀ x, ‖iteratedFDeriv ℝ k (f j) x‖ ≤ s.h j) :
    ContDiff ℝ ∞ (fun x => ∑' j, f j x) := by
  refine contDiff_tsum_of_eventually (v := fun _ => s.h) hf (fun _ _ => s.finite) ?_
  intro k _
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [s.orders.eventually (eventually_ge_atTop k)] with j hj using hd j k hj

/-- A smooth compactly supported spacetime control, agreeing with each
individual control on its own open slab. The common compact spatial set is
retained. The support can reach the accumulation time, but the value there
and all later values vanish. -/
theorem glue {K : Set E} (hK : IsCompact K) {w : ℕ → ℝ × E → F}
    (hf : ∀ j, ContDiffOn ℝ ∞ (w j) (Ioo (s.time j) (s.time (j+1)) ×ˢ univ))
    (hgap : ∀ j, ∃ a b : ℝ, s.time j < a ∧ b < s.time (j+1) ∧
      ∀ z : ℝ × E, z.1 ∈ Ioo (s.time j) (s.time (j+1)) → w j z ≠ 0 → z ∈ Icc a b ×ˢ K)
    (hd : ∀ j k, k ≤ s.m j → ∀ z : ℝ × E, z.1 ∈ Ioo (s.time j) (s.time (j+1)) →
      ‖iteratedFDeriv ℝ k (w j) z‖ ≤ s.h j) :
    ∃ v : ℝ × E → F, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      tsupport v ⊆ Ioo 0 L ×ˢ K ∧
      (∀ j (z : ℝ × E), z.1 ∈ Icc (s.time j) (s.time (j+1)) →
        v z = (Ioo (s.time j) (s.time (j+1)) ×ˢ (univ : Set E)).indicator (w j) z) ∧
      (∀ z : ℝ × E, (∑' j, s.h j) ≤ z.1 → v z = 0) := by
  choose a b ha hb hw using hgap
  let U := fun j => Ioo (s.time j) (s.time (j+1)) ×ˢ (univ : Set E)
  let f := fun j => (U j).indicator (w j)
  have H (j : ℕ) : ContDiff ℝ ∞ (f j) ∧
      ∀ k ≤ s.m j, ∀ z, ‖iteratedFDeriv ℝ k (f j) z‖ ≤ s.h j := by
    refine smooth_zero_extend (isOpen_Ioo.prod isOpen_univ)
      ((isClosed_Icc (a := a j) (b := b j)).prod hK.isClosed) ?_ (hf j) ?_ (s.length j).1.le
      (fun k hk z hz => hd j k hk z hz.1)
    · exact fun z hz => ⟨⟨(ha j).trans_le hz.1.1, hz.1.2.trans_lt (hb j)⟩, mem_univ _⟩
    · exact fun z hz => hw j z hz.1
  let v := fun z => ∑' j, f j z
  have loc (z : ℝ × E) (hz : v z ≠ 0) : ∃ j, z ∈ U j ∧ z ∈ Icc (a j) (b j) ×ˢ K := by
    by_contra hn
    have hz' (j : ℕ) : f j z = 0 := by
      by_cases h : z ∈ U j
      · change (U j).indicator (w j) z = 0
        rw [indicator_of_mem h]
        exact Classical.byContradiction fun h' => hn ⟨j, h, hw j z h.1 h'⟩
      · exact indicator_of_notMem h _
    exact hz (by simp [v, hz'])
  let d := min (a 0) (s.time 1)
  have hd0 : 0 < d := by
    have h₀ : 0 < a 0 := by simpa using ha 0
    have h₁ : 0 < s.time 1 := by simpa using s.time_strictMono (Nat.zero_lt_one)
    exact lt_min h₀ h₁
  have supp : Function.support v ⊆ Icc d (∑' j, s.h j) ×ˢ K := by
    intro z hz
    obtain ⟨j, h, h'⟩ := loc z hz
    refine ⟨⟨?_, (h.1.2.trans (s.time_lt _)).le⟩, h'.2⟩
    cases j with
    | zero => exact (min_le_left _ _).trans h'.1.1
    | succ j =>
      exact (min_le_right _ _).trans
        ((s.time_strictMono.monotone (Nat.succ_le_succ (Nat.zero_le j))).trans h.1.1.le)
  have hbox : IsCompact (Icc d (∑' j, s.h j) ×ˢ K) := isCompact_Icc.prod hK
  refine ⟨v, s.smooth_series (fun j => (H j).1) (fun j => (H j).2),
    HasCompactSupport.of_support_subset_isCompact hbox supp, ?_, ?_, ?_⟩
  · exact (closure_minimal supp hbox.isClosed).trans fun z hz =>
      ⟨⟨hd0.trans_le hz.1.1, hz.1.2.trans_lt s.fits⟩, hz.2⟩
  · intro j z hz
    change (∑' i, f i z) = f j z
    apply tsum_eq_single j
    intro i hij
    change (U i).indicator (w i) z = 0
    apply indicator_of_notMem
    intro hi
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_lt_of_ge hz.1) (hi.1.2.trans_le (s.time_strictMono.monotone h))
    · exact (not_lt_of_ge hz.2) ((s.time_strictMono.monotone h).trans_lt hi.1.1)
  · intro z hz
    by_contra h
    obtain ⟨j, h', _⟩ := loc z h
    exact (not_lt_of_ge hz) (h'.1.2.trans (s.time_lt _))

end Schedule
end NavierStokes.Iteration
