module

public import NavierStokes.Iteration.Smooth
public import NavierStokes.Stress.LineMoments
public import NavierStokes.BoundaryLocal.Jet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compressing smooth inputs into disjoint time slots -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Smooth Iteration

variable {n k : ℕ} {a h R B : ℝ} {K : Set (Point n)}

def slot (a h : ℝ) (z : SpaceTime n) : SpaceTime n := (a+h*z.1,z.2)

theorem slot_smooth (a h : ℝ) : ContDiff ℝ ∞ (slot (n := n) a h) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd

theorem slot_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime n → E} (hs : ContDiff ℝ ∞ F)
    (h₁ : 1 ≤ R) (h₂ : |h| ≤ R) (z : SpaceTime n)
    (hj : JetBound k F (slot a h z) B) :
    JetBound k (F ∘ slot a h) z (B * R^k) := by
  let L : SpaceTime n →L[ℝ] SpaceTime n :=
    (h • ContinuousLinearMap.fst ℝ ℝ (Point n)).prod (ContinuousLinearMap.snd ℝ ℝ (Point n))
  have hL : ‖L‖ ≤ R := by
    refine L.opNorm_le_bound (zero_le_one.trans h₁) fun x => ?_
    change ‖(h*x.1,x.2)‖ ≤ _
    rw [Prod.norm_def,norm_mul,Real.norm_eq_abs]
    exact max_le (mul_le_mul h₂ (norm_fst_le x) (norm_nonneg _) (zero_le_one.trans h₁))
      ((norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) h₁))
  let G := fun p : SpaceTime n => F ((a,(0:Point n)) + p)
  have hg : ContDiff ℝ ∞ G := hs.comp (contDiff_const.add contDiff_id)
  have eq (p : SpaceTime n) : (a,(0:Point n)) + L p = slot a h p := by
    simp [L,slot]
  intro l hl
  have he : F ∘ slot a h = G ∘ L := funext fun p => congrArg F (eq p).symm
  rw [he,L.iteratedFDeriv_comp_right hg _ (by simp : (l : ℕ∞ω) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  apply mul_le_mul _ _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hj.nonneg
  · unfold G
    rw [iteratedFDeriv_comp_add_left,eq]
    exact hj l hl
  · simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (pow_le_pow_left₀ (norm_nonneg L) hL l).trans (pow_le_pow_right₀ h₁ hl)

def unitCore : Set ℝ := Icc (1/4) (3/5)

def packed (a h : ℝ) (F : SpaceTime n → ℝ) := F ∘ slot (-a/h) h⁻¹

theorem packed_eq (a h : ℝ) (F : SpaceTime n → ℝ) (t : ℝ) (x : Point n) :
    packed a h F (t,x) = F ((t-a)/h,x) := by
  simp only [packed,Function.comp_apply,slot]
  congr 2
  ring

theorem packed_jet (hh : h ∈ Ioc 0 1) {F : SpaceTime n → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : ∀ z, JetBound k F z (h^(k+1))) (z : SpaceTime n) :
    JetBound k (packed a h F) z h := by
  have ht := hh.1
  apply (slot_jet hf ((one_le_inv₀ ht).mpr hh.2) (le_of_eq (abs_of_pos (inv_pos.mpr ht)))
    z (hb (slot (-a/h) h⁻¹ z))).mono
  rw [pow_succ,inv_pow,mul_comm (h^k),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

theorem packed_support (hh : 0 < h) {F : SpaceTime n → ℝ}
    (hs : tsupport F ⊆ unitCore ×ˢ K) {z : SpaceTime n} (hz : packed a h F z ≠ 0) :
    z ∈ Icc (a+h/4) (a+3*h/5) ×ˢ K := by
  obtain ⟨t,x⟩ := z
  rw [packed_eq] at hz
  obtain ⟨⟨hl,hr⟩,hx⟩ := hs (subset_tsupport F hz)
  refine ⟨⟨?_,?_⟩,hx⟩
  · linarith [(le_div_iff₀ hh).mp (show 1/4 ≤ (t-a)/h from hl)]
  · linarith [(div_le_iff₀ hh).mp (show (t-a)/h ≤ 3/5 from hr)]
variable {L : ℝ} {p C : ℕ → ℝ}

theorem packing (s : Schedule L p C) (hk : IsCompact K)
    (F : ℕ → Smooth (SpaceTime n)) (hs : ∀ j, tsupport (F j).val ⊆ unitCore ×ˢ K)
    (hb : ∀ j z, JetBound (s.m j) (F j).val z ((s.h j)^(s.m j+1))) :
    ∃ G : Smooth (SpaceTime n), Inside (Ioo 0 L ×ˢ K) G ∧
      ∀ j (z : SpaceTime n), z.1 ∈ Ioo (0:ℝ) 1 →
        G.val (slot (s.time j) (s.h j) z) = (F j).val z := by
  let w := fun j => packed (s.time j) (s.h j) (F j).val
  have hw (j) : ContDiff ℝ ∞ (w j) := (regular (F j)).comp (slot_smooth _ _)
  have hgap (j) : ∃ a b, s.time j < a ∧ b < s.time (j+1) ∧
      ∀ z : SpaceTime n, z.1 ∈ Ioo (s.time j) (s.time (j+1)) → w j z ≠ 0 →
        z ∈ Icc a b ×ˢ K := by
    rw [s.time_succ]
    exact ⟨_,_,by linarith [(s.length j).1],by linarith [(s.length j).1],
      fun _ _ hz => packed_support (s.length j).1 (hs j) hz⟩
  obtain ⟨G,hG,hc,ht,he,_⟩ := s.glue hk (fun j => (hw j).contDiffOn) hgap
    (fun j k h z _ => packed_jet (s.length j) (regular (F j)) (hb j) z k h)
  refine ⟨⟨G,hG⟩,⟨hc,ht⟩,fun j z hz => ?_⟩
  have hh := (s.length j).1
  have ht : (slot (s.time j) (s.h j) z).1 ∈ Ioo (s.time j) (s.time (j+1)) := by
    rw [s.time_succ]
    exact ⟨lt_add_of_pos_right _ (mul_pos hh hz.1),add_lt_add_right (by nlinarith [hz.2]) _⟩
  refine (he j _ (Ioo_subset_Icc_self ht)).trans ?_
  rw [indicator_of_mem (show slot (s.time j) (s.h j) z ∈ Ioo (s.time j) (s.time (j+1)) ×ˢ
    (univ : Set (Point n)) from ⟨ht,mem_univ _⟩)]
  unfold w slot
  rw [packed_eq,add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne']

/-- An answer to a single packed problem can be restricted to each slot
with uniform cost. This forces a finite-order quantitative estimate. -/
theorem uniform_of_packing (hk : IsCompact K)
    (P : (Fin n → Smooth (SpaceTime n)) → ℝ → Prop)
    (hP : ∀ G : Fin n → Smooth (SpaceTime n), (∀ i, Inside (Ioo 0 1 ×ˢ K) (G i)) →
      ∃ M : ℝ, 1 ≤ M ∧ ∀ a h : ℝ, h ∈ Ioc 0 1 →
        ∀ f : Fin n → Smooth (SpaceTime n), (∀ i, tsupport (f i).val ⊆ unitCore ×ˢ K) →
        (∀ i (z : SpaceTime n), z.1 ∈ Ioo (0:ℝ) 1 →
          (G i).val (slot a h z) = (f i).val z) → P f M)
    (hm : ∀ f A B, P f A → A ≤ B → P f B) :
    ∃ k : ℕ, ∃ ε M : ℝ, 0 < ε ∧ 1 ≤ M ∧ ∀ f : Fin n → Smooth (SpaceTime n),
      (∀ i, tsupport (f i).val ⊆ unitCore ×ˢ K) →
      (∀ i z, JetBound k (f i).val z ε) → P f M := by
  obtain ⟨s⟩ := schedule_exists (L := 1) zero_lt_one (p := fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => 1)
  by_contra! hn
  have bad (j : ℕ) := hn (s.m j) ((s.h j)^(s.m j+1)) ((j:ℝ)+1)
    (pow_pos (s.length j).1 _) (by simp)
  choose f hs hb hh using bad
  choose G hg he using fun i => packing s hk (fun j => f j i) (fun j => hs j i)
    (fun j => hb j i)
  obtain ⟨M,_,hM⟩ := hP G hg
  obtain ⟨j,hj⟩ := exists_nat_gt M
  exact hh j (hm _ _ _ (hM (s.time j) (s.h j) (s.length j) (f j) (hs j)
    (fun i => he i j)) (by linarith))

end Smoothing
end NavierStokes.Linear
