module

public import NavierStokes.Observability.AdjointCarleman
public import NavierStokes.Spaces.Whitney
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth extension on open time cylinders

A telescoping partition on the time axis patches compact-cylinder
extensions without asking for any regularity at the temporal endpoints.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {l : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On an open interval we can choose a single smooth ambient
representative. No uniform bound on the ambient extensions is needed. -/
theorem extend_open_cylinder {f : SpaceTime d → E}
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 l ×ˢ closure D.carrier)) :
    ∃ g : SpaceTime d → E, (∀ z, z.1 ∈ Ioo 0 l → ContDiffAt ℝ ∞ g z) ∧
      EqOn f g (Ioo 0 l ×ˢ closure D.carrier) := by
  let δ : ℕ → ℝ := fun n => 1 / (n+1 : ℝ)
  let K (n : ℕ) := Icc (δ n) (l - δ n)
  let U (n : ℕ) := Ioo (δ n) (l - δ n)
  have hd : StrictAnti δ := by
    intro m n h
    exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left (Nat.cast_lt.mpr h) _)
  have hK (n : ℕ) : K n ⊆ U (n+1) := by
    intro t ht
    have h := hd (Nat.lt_succ_self n)
    exact ⟨h.trans_le ht.1,ht.2.trans_lt (sub_lt_sub_left h l)⟩
  have hU (n : ℕ) : U n ⊆ K n := Ioo_subset_Icc_self
  have hI (n : ℕ) : K n ⊆ Ioo 0 l := by
    have h : 0 < δ n := by unfold δ; positivity
    exact fun _ ht => ⟨h.trans_le ht.1,ht.2.trans_lt (sub_lt_self _ h)⟩
  choose χ V hχ _ hs _ _ hv h1 using fun n =>
    smooth_plateau isCompact_Icc isOpen_Ioo (hK n)
  choose G hG _ he using fun n => D.extend_cylinder
    (hf.mono (Set.prod_mono (hI (n+1)) (Subset.refl _)))
  have hχ1 {n m : ℕ} {t : ℝ} (ht : t ∈ U n) (hm : n ≤ m) : χ m t = 1 := by
    have h := hd.antitone hm
    exact h1 m t (hv m ⟨h.trans ht.1.le,ht.2.le.trans (sub_le_sub_left h l)⟩)
  have hδ {t : ℝ} (ht : t ∈ Ioo 0 l) : ∃ N, t ∈ U N := by
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.mpr ht.2))
    exact ⟨N,(lt_min_iff.mp hN).1,lt_sub_comm.mp (lt_min_iff.mp hN).2⟩
  let g (n : ℕ) (z : SpaceTime d) := (χ (n+1) z.1 - χ n z.1) • G (n+1) z
  let g₀ (z : SpaceTime d) := χ 0 z.1 • G 0 z
  have hsum {N : ℕ} {z : SpaceTime d} (ht : z.1 ∈ U N) :
      (∑' n, g n z) = ∑ n ∈ Finset.range N, g n z := by
    refine tsum_eq_sum fun n hn => ?_
    have hn' := not_lt.mp (mt Finset.mem_range.mpr hn)
    simp only [g,hχ1 ht (Nat.le_succ_of_le hn'),hχ1 ht hn',sub_self,zero_smul]
  refine ⟨fun z => g₀ z + ∑' n, g n z,?_,?_⟩
  · intro z ht
    obtain ⟨N,hN⟩ := hδ ht
    have hc : ContDiff ℝ ∞ (fun y => g₀ y + ∑ n ∈ Finset.range N, g n y) := by
      exact (((hχ 0).comp contDiff_fst).smul (hG 0)).add
        (ContDiff.sum fun i _ =>
          (((hχ (i+1)).sub (hχ i)).comp contDiff_fst).smul (hG (i+1)))
    refine hc.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hN)] with y hy
    exact congrArg (g₀ y + ·) (hsum (z := y) hy)
  · intro z hz
    obtain ⟨N,hN⟩ := hδ hz.1
    have hge (m n : ℕ) (hm : m ≤ n) : χ m z.1 • G n z = χ m z.1 • f z := by
      by_cases hc : χ m z.1 = 0
      · rw [hc,zero_smul,zero_smul]
      have hmem : z.1 ∈ K (m+1) := hU _ (hs m (subset_closure hc))
      have h := hd.antitone (Nat.succ_le_succ hm)
      have ht : z.1 ∈ K (n+1) := ⟨h.trans hmem.1,hmem.2.trans (sub_le_sub_left h l)⟩
      rw [he n (show z ∈ K (n+1) ×ˢ closure D.carrier from ⟨ht,hz.2⟩)]
    have hg (n : ℕ) : g n z = χ (n+1) z.1 • f z - χ n z.1 • f z := by
      unfold g
      rw [sub_smul,hge _ _ le_rfl,hge _ _ (Nat.le_succ n)]
    change f z = g₀ z + ∑' n, g n z
    rw [hsum hN,show g₀ z = _ from hge 0 0 le_rfl]
    simp only [hg]
    rw [Finset.sum_range_sub (fun n => χ n z.1 • f z),hχ1 hN le_rfl,one_smul,add_comm,sub_add_cancel]

end NavierStokes.Observability.Heat
