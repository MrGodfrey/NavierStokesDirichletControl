module

public import NavierStokes.Layers.QuantWeights
public import NavierStokes.Layers.SmallPairs
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


def Sample.whole {T : D.TubeWidth} {I : Set ℝ} (s : T.Sample I) : T.Sample univ :=
  ⟨s.δ,s.t,s.x,s.pos,s.small,mem_univ _,s.inside,s.core⟩

variable {E : Type*} [NormedAddCommGroup E]

def QuantDecay (k : ℕ) (F : Flow d → T.Sample univ → E) : Prop :=
  ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 < p.2 ∧ ∀ {A : Flow d} {B : ℝ},
    ContDiff ℝ ∞ A.uncurry → 0 ≤ B → OnClosure D k A.uncurry B →
      ∀ s, ‖F A s‖ ≤ major p s.z * B

namespace QuantDecay

variable {T} {F G : Flow d → T.Sample univ → E}

theorem result (h : T.QuantDecay k F) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {A : Flow d} {B : ℝ},
      ContDiff ℝ ∞ A.uncurry → 0 ≤ B → OnClosure D k A.uncurry B →
        ∀ {I : Set ℝ} (s : T.Sample I), ‖F A s.whole‖ ≤ C*B*Real.exp (-c*s.z) := by
  obtain ⟨p,hp,hq,h⟩ := h
  refine ⟨_,_,hp,hq,?_⟩
  intro A B ha hB hb I s
  rw [mul_right_comm]
  exact h ha hB hb s.whole

theorem congr (h : T.QuantDecay k F)
    (he : ∀ {A : Flow d}, ContDiff ℝ ∞ A.uncurry → ∀ s, F A s = G A s) :
    T.QuantDecay k G := by
  obtain ⟨p,hp,hq,h⟩ := h
  refine ⟨p,hp,hq,?_⟩
  intro A B ha hB hb s
  rw [← he ha]
  exact h ha hB hb s

theorem add (h : T.QuantDecay k F) (g : T.QuantDecay k G) :
    T.QuantDecay k (fun A s => F A s + G A s) := by
  obtain ⟨a,ha,ha',he⟩ := h
  obtain ⟨b,hb,hb',hd⟩ := g
  refine ⟨(a.1+b.1,min a.2 b.2),add_nonneg ha hb,lt_min ha' hb',?_⟩
  intro A B hA hB h s
  apply (norm_add_le _ _).trans
  apply (add_le_add (he hA hB h s) (hd hA hB h s)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (major_add s.zpos.le ha hb) hB

theorem neg (h : T.QuantDecay k F) : T.QuantDecay k (fun A s => -F A s) := by
  obtain ⟨p,hp,hq,h⟩ := h
  exact ⟨p,hp,hq,fun ha hB hb s => (norm_neg _).le.trans (h ha hB hb s)⟩

theorem sub (h : T.QuantDecay k F) (g : T.QuantDecay k G) :
    T.QuantDecay k (fun A s => F A s - G A s) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem delta [NormedSpace ℝ E] (h : T.QuantDecay k F) :
    T.QuantDecay k (fun A s => s.δ • F A s) := by
  obtain ⟨p,hp,hq,h⟩ := h
  refine ⟨p,hp,hq,?_⟩
  intro A B ha hB hb s
  rw [norm_smul,Real.norm_of_nonneg s.pos.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.small).trans (h ha hB hb s)

theorem factor {u : T.Sample univ → ℝ} (hu : Decays u) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry → 0 ≤ B →
      OnClosure D k A.uncurry B → ∀ s, ‖F A s‖ ≤ ‖u s‖ * (C*B)) :
    T.QuantDecay k F := by
  obtain ⟨p,hp,hq,h⟩ := hu
  refine ⟨(p.1*C,p.2),mul_nonneg hp hc,hq,?_⟩
  intro A B ha hB hb s
  apply (he ha hB hb s).trans
  apply (mul_le_mul_of_nonneg_right (h s) (mul_nonneg hc hB)).trans
  unfold major
  dsimp
  exact le_of_eq (by ring)

theorem times [NormedSpace ℝ E] {u : T.Sample univ → ℝ} (hu : Decays u)
    {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry → 0 ≤ B →
      OnClosure D k A.uncurry B → ∀ s, ‖F A s‖ ≤ C*B) :
    T.QuantDecay k (fun A s => u s • F A s) := by
  apply factor hu hc
  intro A B ha hB hb s
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (he ha hB hb s) (norm_nonneg _)

theorem lift (h : T.QuantDecay k F) : T.QuantDecay (k+1) F := by
  obtain ⟨p,hp,hq,h⟩ := h
  exact ⟨p,hp,hq,fun ha hB hb => h ha hB fun z hz => (hb z hz).lower (Nat.le_succ _)⟩

theorem bend (h : T.QuantDecay k F) :
    T.QuantDecay (k+1) (fun A => F (T.bend A)) := by
  obtain ⟨C,hC,hc⟩ := T.bend_bound k
  obtain ⟨p,hp,hq,h⟩ := h
  refine ⟨(p.1*C,p.2),mul_nonneg hp hC,hq,?_⟩
  intro A B ha hB hb s
  apply (h (T.bend_smooth ha) (mul_nonneg hC hB) (hc ha hB hb) s).trans
  unfold major
  dsimp
  exact le_of_eq (by ring)

end QuantDecay

end NavierStokes.Domain.TubeWidth
