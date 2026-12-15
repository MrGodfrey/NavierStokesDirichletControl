module

public import NavierStokes.Linear.SmoothingRetimeJet
public import NavierStokes.Spaces.Partition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A finite-order bound for the four-wave construction by packing -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Smooth
variable {n : ℕ} {D : Domain n} {Q : Set (Point n)} {j : Fin n}
    {I J : Set ℝ} {a h : ℝ} {χ : Smooth ℝ}


theorem unit_cut :
    ∃ χ : Smooth ℝ, HasCompactSupport χ.val ∧ HasCompactSupport (χ^2).val ∧
      tsupport χ.val ⊆ Ioo (0:ℝ) (2/3) ∧ ∀ t ∈ unitCore, χ.val t = 1 := by
  obtain ⟨f,V,hf,hc,hs,_,_,hv,he⟩ := smooth_plateau (K := unitCore) isCompact_Icc
    (U := Ioo (0:ℝ) (2/3)) isOpen_Ioo (Icc_subset_Ioo (by norm_num) (by norm_num))
  refine ⟨⟨f,hf⟩,hc,hc.mono ?_,hs,fun t ht => he t (hv ht)⟩
  intro t ht h
  change f t = 0 at h
  exact ht (by change f t ^ 2 = 0; simp [h])

def BoxAnswer (D : Domain 2) (I : Set ℝ) (Q : Set (Point 2)) (k : ℕ)
    (f : Fin 2 → Smooth (SpaceTime 2)) (B R : ℝ) : Prop :=
  ∃ (W : Fin 4 → Wave D I Q 0) (p : Smooth (SpaceTime 2)),
    Inside (I ×ˢ Q) p ∧ corrected f W p 1 = 0 ∧
      (∀ i, WaveBounds k (W i) B R) ∧ Full k p.val R

variable {P : Domain 2} {K S : Set (Point 2)} {k : ℕ}
    {f g : Fin 2 → Smooth (SpaceTime 2)} {B R : ℝ}

theorem BoxAnswer.mono (ans : BoxAnswer P I S k f B R) {B' R' : ℝ}
    (h : B ≤ B') (q : R ≤ R') : BoxAnswer P I S k f B' R' := by
  obtain ⟨W,p,hp,he,hw,hb⟩ := ans
  exact ⟨W,p,hp,he,fun i => (hw i).mono h q,hb.mono q⟩

theorem BoxAnswer.pull (ans : BoxAnswer P I S k f B R)
    (hr : Retimes I J a h χ) (he : g 1 = pull a h (χ^2) (f 1))
    {M M' L : ℝ} (hχ : Full (n := 2) k (fun z => χ.val z.1) M)
    (hψ : Full (n := 2) k (fun z => (χ^2).val z.1) M')
    (h₁ : 1 ≤ L) (h₂ : |h| ≤ L) :
    BoxAnswer P J S k g (2^k*M*(B*L^k)) (2^k*M'*(R*L^k)) := by
  obtain ⟨W,p,hp,hc,hw,hb⟩ := ans
  exact ⟨hr.wave ∘ W,Smoothing.pull a h (χ^2) p,hr.sq.inside hp,
    hr.corrected_eq_zero hc he,fun i => (hw i).pull hr hχ hψ h₁ h₂,
    hb.pull (regular p) hψ h₁ h₂ a⟩

open Stress.BoxVolume

theorem normalized_moments {l r : Fin 2 → ℝ} (hlr : ∀ i, l i < r i)
    (hQ : P.IsInteriorControl (region l r)) (hk : IsCompact K) (hi : K ⊆ region l r)
    (k : ℕ) :
    ∃ d : ℕ, ∃ ε M : ℝ, 0 < ε ∧ 1 ≤ M ∧ ∀ f : Fin 2 → Smooth (SpaceTime 2),
      (∀ i, tsupport (f i).val ⊆ unitCore ×ˢ K) →
      (∀ i, Full d (f i).val ε) →
      BoxAnswer P (Ioo 0 (2/3)) (region l r) k f M M := by
  apply uniform_of_packing hk
    (fun f M => BoxAnswer P (Ioo 0 (2/3)) (region l r) k f M M) _
    (fun _ _ _ ans h => ans.mono h h)
  intro G hG
  have hf (i) : Inside (Ioo (0:ℝ) 1 ×ˢ region l r) (G i) :=
    ⟨(hG i).1,Set.Subset.trans (hG i).2 (prod_mono (Subset.refl _) hi)⟩
  obtain ⟨W,p,hp,_,he⟩ := momentfields hlr isOpen_Ioo hQ hf
  obtain ⟨C,hC,hw,hb⟩ := family_bounds W hp k
  have ans : BoxAnswer P (Ioo 0 1) (region l r) k G C C := ⟨W,p,hp,he,hw,hb⟩
  obtain ⟨χ,hχ,hψ,hs,hx⟩ := unit_cut
  obtain ⟨A,_,hA⟩ := time_full 2 k hχ
  obtain ⟨B,_,hB⟩ := time_full 2 k hψ
  refine ⟨max 1 (max (2^k*A*(C*1^k)) (2^k*B*(C*1^k))),le_max_left _ _,?_⟩
  intro a h hh f ht hc
  have hr : Retimes (Ioo 0 1) (Ioo 0 (2/3)) a h χ :=
    ⟨hh.1.ne',fun _ h _ => hs h⟩
  have hg : f 1 = pull a h (χ^2) (G 1) := by
    apply Smooth.ext
    intro z
    change (f 1).val z = (χ.val z.1)^2 * (G 1).val (slot a h z)
    by_cases hz : z.1 ∈ Ioo (0:ℝ) 1
    · rw [hc 1 z hz]
      by_cases hu : z.1 ∈ unitCore
      · rw [hx _ hu,one_pow,one_mul]
      rw [image_eq_zero_of_notMem_tsupport (f := (f 1).val) (x := z) fun h => hu (ht 1 h).1,
        mul_zero]
    have h₁ : z.1 ∉ tsupport χ.val := fun h => hz ⟨(hs h).1,by linarith [(hs h).2]⟩
    have h₂ : z ∉ tsupport (f 1).val := fun h => hz
      ((Icc_subset_Ioo (by norm_num) (by norm_num) : unitCore ⊆ Ioo (0:ℝ) 1) (ht 1 h).1)
    rw [image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂]
    norm_num
  exact (ans.pull hr hg hA hB le_rfl (by rw [abs_of_pos hh.1];exact hh.2)).mono
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

end Smoothing
end NavierStokes.Linear
