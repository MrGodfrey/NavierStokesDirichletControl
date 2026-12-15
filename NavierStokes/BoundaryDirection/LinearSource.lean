module

public import NavierStokes.BoundaryDirection.LinearRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local smoothness and source estimates of the corrected solution

The data required for time smoothing use the same extension as the lifted equation. No compatibility at either end of the large time interval is required.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

variable [NeZero d] {B A : Background d} {x : D.VGraph} {v : ℝ → D.VGraph} {e : D.Path}
  {k : ℕ} {S : ℝ}

namespace WallEvolution

omit [NeZero d] in
theorem mono (H : WallEvolution D B A a b x v e R) (h : R ≤ S) :
    WallEvolution D B A a b x v e S :=
  ⟨H.initial,H.state.mono h,H.div,H.pressure⟩

theorem localForm (H : WallEvolution D B A a b x v e R) :
    LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion (B.forward D)
      (Ioo a b) v (bodySlice D (counter_smooth B A).continuous) :=
  H.solve.localForm D.massInclusion_compact D.massInclusion_injective (B.forward_smooth D)
    (body_force_smooth D (counter_smooth B A))

theorem orders (H : WallEvolution D B A a b x v e R) (hd : d = 2 ∨ d = 3) :
    ∀ k, SmoothOrder D k (D.massInclusion ∘ v) (Ioo a b) := by
  apply (H.localForm.orders (B.forward_smooth D) (fun k => B.forward_lift D k hd) ?_).1
  exact fun k => ⟨bodySobolev D (counter_smooth B A) k,
    (bodySobolev_smooth D (counter_smooth B A) k).contDiffOn,
    fun s _ => bodySobolev_apply D (counter_smooth B A) k s⟩

omit [NeZero d] in
theorem source_bound (D : Domain d) (B : Background d) (p q : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b R : ℝ} {A : Background d} {x : D.VGraph}
      {v : ℝ → D.VGraph} {e : D.Path}, WallEvolution D B A a b x v e R →
      p ≤ a → b ≤ q → b-a ≤ 1 →
      (∀ t ∈ Icc a b, ∀ y ∈ closure D.carrier, JetBound (k+2) A.field (t,y) R) →
      ∀ t ∈ Ioo a b, ‖v t‖ ≤ C*R ∧
        ∀ y ∈ D.carrier, JetBound k (counter B A) (t,y) (C*R) := by
  obtain ⟨L,hL,hl⟩ := counter_bound D B p q k
  have hb := bodyCost_nonneg D
  refine ⟨1 + bodyCost D + L,by linarith,?_⟩
  intro a b R A x v e H hp hq hlen hA t ht
  have hi := Ioo_subset_Icc_self ht
  have h₁ := H.state.h1 _ hi
  have hR := (norm_nonneg _).trans h₁
  constructor
  · have h₂ := (body_state D A (hi.1.trans hi.2) hlen hR fun s hs y hy =>
      (hA s hs y (subset_closure hy)).lower (by omega)).h1 t hi
    change ‖D.toH1Graph (v t)‖ ≤ _
    rw [show D.toH1Graph (v t) = totalJet D A v t - bodyJet D A t by
      rw [totalJet,add_sub_cancel_left]]
    refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    nlinarith only [mul_nonneg hL hR]
  intro y hy
  exact (hl (Icc_subset_Icc hp hq hi) hy (hA t hi y (subset_closure hy))).mono
    (mul_le_mul_of_nonneg_right (by linarith) hR)

theorem field_estimate (D : Domain d) (B : Background d) (hd : d = 2 ∨ d = 3)
    (p q : ℝ) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a b R δ : ℝ} {A : Background d} {x : D.VGraph}
      {v : ℝ → D.VGraph} {e : D.Path}, WallEvolution D B A a b x v e R →
      p ≤ a → b ≤ q → b-a ≤ 1 →
      (∀ t ∈ Icc a b, ∀ y ∈ closure D.carrier, JetBound (3*l+2*d+3) A.field (t,y) R) →
      0 < δ → δ ≤ 1 → ∀ t ∈ Ioo a b, a+δ ≤ t → ∀ y ∈ closure D.carrier,
      ‖iteratedFDerivWithin ℝ l (field (D.massInclusion ∘ v))
        (Ioo a b ×ˢ closure D.carrier) (t,y)‖ ≤ C * δ⁻¹^N * R := by
  obtain ⟨M,hM⟩ := DriftJet.of_lift (B.forward_smooth D)
    (fun k => B.forward_lift D k hd) (isCompact_Icc (a := p) (b := q))
  obtain ⟨N,hN⟩ := interior_field_bound D l
  obtain ⟨C,hC,hc⟩ := hN M hM.nonneg
  obtain ⟨L,hL,hl⟩ := source_bound D B p q (3*l+2*d+1)
  refine ⟨C*L,one_le_mul_of_one_le_of_one_le hC hL,N,?_⟩
  intro a b R δ A x v e H hp hq hlen hA hδ hs t ht hgap y hy
  have hg := hc (counter_smooth B A) H.localForm
    (hM.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hp hq)))
    (hl H hp hq hlen hA) hδ hs t ht hgap y hy
  exact hg.trans (le_of_eq (by ring))

end WallEvolution

end NavierStokes.BoundaryDirection
