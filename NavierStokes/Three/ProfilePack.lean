module

public import NavierStokes.Three.ProfileScale
public import NavierStokes.Spaces.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Disjoint-slot compression preserving all three moments -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Linear Linear.Smoothing Stress Stress.Smooth Stress.Line

variable {D : Domain 3} {Q : Set (Point 3)} {I J : Set ℝ}
  {a h N B M : ℝ} {k m : ℕ} {χ : Smooth ℝ}


open Iteration BoxVolume

variable {T : Set ℝ} {K : Set (Point 3)} {p C : ℕ → ℝ}

private theorem small_gap (ht : IsCompact T) (hi : T ⊆ Ioo 0 (2/3)) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ T, r ≤ y := by
  obtain ⟨r,hr,hm⟩ := (ht.insert 1).exists_isLeast (insert_nonempty 1 _)
  refine ⟨r,?_,fun y hy => hm (mem_insert_of_mem _ hy)⟩
  rcases hr with rfl | hr
  · exact zero_lt_one
  exact (hi hr).1

private theorem packing_slot (s : Schedule 1 p C)
    (ht : IsCompact T) (hi : T ⊆ Ioo 0 (2/3)) (hk : IsCompact K)
    (F : ℕ → Proto) (hs : ∀ j, Supported (T ×ˢ K) (F j))
    (hb : ∀ j, Full (s.m j) (F j).val ((s.h j)^(s.m j+1))) :
    ∃ G : Proto, Inside (Ioo 0 1 ×ˢ K) G ∧
      (∀ j (z : SpaceTime 3), z.1 ∈ Icc (s.time j) (s.time (j+1)) →
        G.val z = (Ioo (s.time j) (s.time (j+1)) ×ˢ (univ : Set (Point 3))).indicator
          (packed (s.time j) (s.h j) (F j).val) z) ∧
      (∀ z : SpaceTime 3, (∑' j, s.h j) ≤ z.1 → G.val z = 0) := by
  obtain ⟨r,hr,hr'⟩ := small_gap ht hi
  let w := fun j => packed (s.time j) (s.h j) (F j).val
  have hw (j) : ContDiff ℝ ∞ (w j) := (regular (F j)).comp (slot_smooth _ _)
  have hgap (j) : ∃ a b, s.time j < a ∧ b < s.time (j+1) ∧
      ∀ z : SpaceTime 3, z.1 ∈ Ioo (s.time j) (s.time (j+1)) → w j z ≠ 0 →
        z ∈ Icc a b ×ˢ K := by
    have hh := (s.length j).1
    rw [s.time_succ]
    refine ⟨s.time j + s.h j * r,s.time j + 2*s.h j/3,lt_add_of_pos_right _
      (mul_pos hh hr),by linarith,?_⟩
    rintro ⟨t,x⟩ _ hz
    unfold w at hz
    rw [packed_eq] at hz
    obtain ⟨hl,hx⟩ := hs j (subset_tsupport _ hz)
    change (t-s.time j)/s.h j ∈ T at hl
    refine ⟨⟨?_,?_⟩,hx⟩
    · change _ ≤ t
      linarith only [(le_div_iff₀ hh).mp (hr' _ hl)]
    · change t ≤ _
      linarith only [(div_lt_iff₀ hh).mp (hi hl).2]
  obtain ⟨G,hG,hc,hg,he,hz⟩ := s.glue hk (fun j => (hw j).contDiffOn) hgap
    (fun j k h z _ => packed_jet (s.length j) (regular (F j)) (hb j) z k h)
  exact ⟨⟨G,hG⟩,⟨hc,hg⟩,he,hz⟩

private theorem slab (s : Schedule 1 p C) {t : ℝ} (ht : 0 ≤ t)
    (he : t < ∑' j,s.h j) : ∃ j, t ∈ Icc (s.time j) (s.time (j+1)) := by
  classical
  have hs : ∃ j, t < s.time j := (s.time_tendsto.eventually (lt_mem_nhds he)).exists
  have hb := Nat.find_spec hs
  have hl (j : ℕ) (hj : j < Nat.find hs) := Nat.find_min hs hj
  generalize Nat.find hs = n at hb hl
  cases n with
  | zero => rw [s.time_zero] at hb; exact (ht.not_gt hb).elim
  | succ j => exact ⟨j,le_of_not_gt (hl j (Nat.lt_succ_self j)),hb.le⟩

theorem packing_moments (s : Schedule 1 p C) (ht : IsCompact T) (hi : T ⊆ Ioo 0 (2/3))
    (hk : IsCompact K) (F : ℕ → Body)
    (hs : ∀ j i, Supported (T ×ˢ K) (F j i))
    (hb : ∀ j i, Full (s.m j) (F j i).val ((s.h j)^(s.m j+1)))
    (hm : ∀ j t p, Rotation.moment D (F j) t p = 0) :
    ∃ G : Body, (∀ i, Inside (Ioo 0 1 ×ˢ K) (G i)) ∧
      ZeroMoments (Ioo 0 1) D.carrier G ∧
      ∀ j i (z : SpaceTime 3), z.1 ∈ Ioo (0:ℝ) 1 →
        (G i).val (slot (s.time j) (s.h j) z) = (F j i).val z := by
  choose G hg he hz using fun i => packing_slot s ht hi hk (fun j => F j i)
    (fun j => hs j i) (fun j => hb j i)
  refine ⟨G,hg,?_,?_⟩
  · intro t ht b₁ b₂ r
    by_cases h : t < ∑' j,s.h j
    · obtain ⟨j,hj⟩ := slab s ht.1.le h
      by_cases hy : t ∈ Ioo (s.time j) (s.time (j+1))
      · have e (i) (x : Point 3) : ev (t,x) (G i) =
            ev ((t-s.time j)/s.h j,x) (F j i) := by
          change (G i).val (t,x) = _
          rw [he i j _ hj,indicator_of_mem (show (t,x) ∈ Ioo (s.time j) (s.time (j+1)) ×ˢ (univ : Set (Point 3)) from ⟨hy,mem_univ _⟩),packed_eq]
          rfl
        simp_rw [e]
        exact Rotation.zero_of_moment (I := univ) (hm j) _ (mem_univ _) _ _ _
      · have e (i) (x : Point 3) : ev (t,x) (G i) = 0 := by
          change (G i).val (t,x) = _
          rw [he i j _ hj,indicator_of_notMem (show (t,x) ∉ Ioo (s.time j) (s.time (j+1)) ×ˢ (univ : Set (Point 3)) from fun h => hy h.1)]
        simp [e]
    · have e (i) (x : Point 3) : ev (t,x) (G i) = 0 := hz i (t,x) (le_of_not_gt h)
      simp [e]
  · intro j i z hz
    have hh := (s.length j).1
    have ht : (slot (s.time j) (s.h j) z).1 ∈ Ioo (s.time j) (s.time (j+1)) := by
      rw [s.time_succ]
      exact ⟨lt_add_of_pos_right _ (mul_pos hh hz.1),add_lt_add_right (by nlinarith [hz.2]) _⟩
    rw [he i j _ (Ioo_subset_Icc_self ht),
      indicator_of_mem (show slot (s.time j) (s.h j) z ∈ Ioo (s.time j) (s.time (j+1)) ×ˢ
        (univ : Set (Point 3)) from ⟨ht,mem_univ _⟩)]
    unfold slot
    rw [packed_eq,add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne']

end NavierStokes.Three
