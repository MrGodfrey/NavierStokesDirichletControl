module

public import NavierStokes.BoundaryDirection.MixedConstants
public import NavierStokes.BoundaryDirection.MixedTail
import Mathlib.Tactic.Positivity

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}


open Real

theorem mixed_correction (D : Domain d) (G : Background d) (hd : d=2 ∨ d=3)
    (s t : ℝ) {P : ℝ} (hp : 1 ≤ P) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ {a b B δ : ℝ}, s ≤ a → b ≤ t → a ≤ b → b-a ≤ 1 →
      0 ≤ B → δ ∈ Ioc 0 1 → B ≤ ε*(δ^2*√δ) →
      ∀ {z : ℝ → D.gradientGraph (Point d)} {u A F : D.Path} {p : ℝ → D.Bulk ℝ},
      StrongState D a b z u (P*B/(δ^2*√δ)) →
      SupSize D a b (D.H1Embed ∘ z) (P*B/√δ) →
      (∀ t ∈ Icc a b, D.DivFree (D.H1Embed (z t))) →
      TimeBound a b F (P*B) → DualSize D a b F (P*B*δ) →
      DualSize D a b (A-F) (P*B^2*√δ) → MemLp p 2 (timeMeasure a b) →
      (∀ᵐ t ∂timeMeasure a b, ∃ c, SelfAt D (z t) c ∧
        MomentumAt D G t (z t).val (u t) (p t) (F t-c)) →
      ∃ w e f, MixedCorrection D G a b z u A w e f (C*B) (C*B*δ) (C*B^2*√δ) ∧
        P*B/(δ^2*√δ)+C*B ≤ 1 := by
  obtain ⟨M,hM,hG⟩ := forward_bound G D s t
  obtain ⟨X,Y,hX,hY,he⟩ := DualEstimate.exists_estimate D hd
  obtain ⟨C,ε,hC,hε,hk⟩ := correction_constants hp
    (abs_nonneg (mixedNorm D (Entry.interaction D hd))) (abs_nonneg (mixedNorm D (selfLoad D hd))) hX hY
    (responseCost_ge D hM) (show 0 ≤ dualCost M by unfold dualCost;positivity)
  refine ⟨C,ε,hC,hε,?_⟩
  intro a b B δ ha hb hab hl hB hδ hs z u A F p hz hmax hdiv hf hF hA hP hm
  obtain ⟨hs',hr,hj,ht,h1⟩ := hk hB hδ hs
  have hz' := hz.rate.nonneg
  have hn := hf.nonneg
  have hi := responseCost_ge D hM
  have hs'' := le_trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_abs_self _) hz') (zero_le_one.trans hi)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _)
        (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn))) hs'
  obtain ⟨w,e,f,hw⟩ := raw_correction hd he hab hl (hG.restrict ha hb) hz hmax hdiv
    hf hF hA hP hm hs''
  exact ⟨w,e,f,hw.mono hr hj ht,h1⟩

end NavierStokes.Linear.Boundary
