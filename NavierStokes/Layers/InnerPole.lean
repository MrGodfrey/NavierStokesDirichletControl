module

public import NavierStokes.Layers.InnerProduct
import Mathlib.Tactic.Module

/-! # The two singular orders modulo uniformly decaying terms -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {ε : ℝ} {D : Domain d} {T : D.TubeWidth}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Stage (T : D.TubeWidth) (ε : ℝ) (E : Type) := T.Sample (Icc 0 ε) → E

def evaluate (T : D.TubeWidth) (ε : ℝ) (A : Sheet d E) : T.Stage ε E :=
  fun s => A s.t s.x s.z s.angle

def singular (F : T.Stage ε E) : T.Stage ε E := fun s => s.δ⁻¹ • F s

structure Expansion (F : T.Stage ε E) (A : Sheet d E) : Prop where
  series : Inner ε A
  lower : Decays (fun s => F s - s.δ⁻¹ • A s.t s.x s.z s.angle)

structure Pole (F : T.Stage ε E) (A : Sheet d E) : Prop where
  series : Inner ε A
  lower : ∃ B, Expansion (F - singular (singular (T.evaluate ε A))) B

variable {F G : T.Stage ε E} {A B : Sheet d E}

def OnWall (D : Domain d) (ε : ℝ) (A B : Sheet d E) :=
  ∀ t ∈ Icc 0 ε, ∀ x ∈ frontier D.carrier, ∀ z θ, A t x z θ = B t x z θ

theorem drop_order [CompleteSpace E] (ha : Inner ε A) (hz : OnWall D ε A 0) :
    ∃ B : Sheet d E, Inner ε B ∧ singular (T.evaluate ε A) = T.evaluate ε B ∧
      ∀ t x, x ∈ frontier D.carrier → ∀ z θ,
        B t x z θ = z • fderiv ℝ (fun y => A t y z θ) x (T.inward x) := by
  obtain ⟨U,hu,h,h'⟩ := ha.divide T
  refine ⟨_,hu.weight,?_,fun t x hx z θ => congrArg (z • ·) (h' t x hx z θ)⟩
  funext s
  have he := h s.t s.x s.core s.z s.angle
  rw [hz s.t s.time _ (T.foot_mem s.tube) s.z s.angle] at he
  simp only [Pi.zero_apply,sub_zero,s.depth_eq] at he
  simp only [singular,evaluate,he,smul_smul,← mul_assoc,inv_mul_cancel₀ s.pos.ne',one_mul]

namespace Expansion

theorem basic (T : D.TubeWidth) (h : Inner ε A) :
    Expansion (singular (T.evaluate ε A)) A := by
  refine ⟨h,?_⟩
  simpa only [singular,evaluate,sub_self] using! (Decays.zero (T := T) (I := Icc 0 ε) (E := E))

theorem bounded (h : Decays F) : Expansion F 0 := by
  refine ⟨.zero Cell.zero,?_⟩
  simpa only [Pi.zero_apply,smul_zero,sub_zero] using h

theorem add (h : Expansion F A) (k : Expansion G B) : Expansion (F+G) (A+B) := by
  refine ⟨h.series.add k.series,(h.lower.add k.lower).congr ?_⟩
  intro s
  simp only [Pi.add_apply,smul_add]
  abel

theorem sub (h : Expansion F A) (k : Expansion G B) : Expansion (F-G) (A-B) := by
  refine ⟨h.series.sub k.series,(h.lower.sub k.lower).congr ?_⟩
  intro s
  simp only [Pi.sub_apply,smul_sub]
  abel

theorem cong (h : Expansion F A) (he : ∀ s, F s = G s) : Expansion G A :=
  (funext he : F = G) ▸ h

theorem cancel [CompleteSpace E] (h : Expansion F A) (he : OnWall D ε A 0) : Decays F := by
  obtain ⟨B,hB,hb,_⟩ := drop_order (T := T) h.series he
  apply (h.lower.add (hB.decay (T := T))).congr
  intro s
  rw [← show _ = B s.t s.x s.z s.angle from congrFun hb s]
  exact sub_add_cancel _ _

end Expansion

namespace Pole

theorem basic (T : D.TubeWidth) (h : Inner ε A) :
    Pole (singular (singular (T.evaluate ε A))) A := by
  refine ⟨h,?_⟩
  rw [sub_self]
  exact ⟨_,Expansion.bounded Decays.zero⟩

theorem of_expansion (h : Expansion F A) : Pole F 0 := by
  refine ⟨.zero Cell.zero,_,h.cong ?_⟩
  intro s
  simp [singular,evaluate]

theorem bounded (h : Decays F) : Pole F 0 := of_expansion (Expansion.bounded h)

theorem add (h : Pole F A) (k : Pole G B) : Pole (F+G) (A+B) := by
  obtain ⟨U,hu⟩ := h.lower
  obtain ⟨V,hv⟩ := k.lower
  refine ⟨h.series.add k.series,_,(hu.add hv).cong ?_⟩
  intro s
  simp only [Pi.add_apply,Pi.sub_apply,singular,evaluate,smul_add]
  abel

theorem sub (h : Pole F A) (k : Pole G B) : Pole (F-G) (A-B) := by
  obtain ⟨U,hu⟩ := h.lower
  obtain ⟨V,hv⟩ := k.lower
  refine ⟨h.series.sub k.series,_,(hu.sub hv).cong ?_⟩
  intro s
  simp only [Pi.sub_apply,singular,evaluate,smul_sub]
  abel

theorem cong (h : Pole F A) (he : ∀ s, F s = G s) : Pole G A :=
  (funext he : F = G) ▸ h

theorem cancel [CompleteSpace E] (h : Pole F A) (he : OnWall D ε A 0) : ∃ B, Expansion F B := by
  obtain ⟨B,hB,hb,_⟩ := drop_order (T := T) h.series he
  obtain ⟨U,hu⟩ := h.lower
  rw [hb] at hu
  refine ⟨_,(hu.add (Expansion.basic T hB)).cong ?_⟩
  intro s
  exact sub_add_cancel _ _

theorem sum {ι : Type} [Fintype ι] {U : ι → T.Stage ε E} {V : ι → Sheet d E}
    (h : ∀ i, Pole (U i) (V i)) : Pole (∑ i,U i) (∑ i,V i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact bounded Decays.zero
  | @insert i a hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

end Pole
end NavierStokes.Domain.TubeWidth
