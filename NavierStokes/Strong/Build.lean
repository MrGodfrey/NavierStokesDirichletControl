module

public import NavierStokes.Strong.Flow
public import NavierStokes.Stokes.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Constructing both bounded linear maps from the uniqueness estimate -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open Stokes

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem toLp_self (g : Force H a b) : (Lp.memLp g).toLp _ = g :=
  Lp.ext (Lp.memLp g).coeFn_toLp

omit [InnerProductSpace ℝ V] [CompleteSpace V] [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem bound_prod (z : Data V H a b) (s : ℝ) (hs : s^2 ≤ ‖z.1‖^2 + ‖z.2‖^2) :
    s ≤ 2 * ‖z‖ := by
  nlinarith only [hs,norm_nonneg z,sq_nonneg ‖z‖,
    pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2]

def MaximalBound (i : V →L[ℝ] H) (a b : ℝ) : Prop :=
  ∀ {z : Data V H a b} {w : ℝ → V} {d : Force H a b},
    StrongSolution i a b z.1 z.2 w d →
    (∀ t ∈ Icc a b, ‖w t‖^2 ≤ ‖z.1‖^2 + ‖z.2‖^2) ∧
      ‖d‖^2 ≤ ‖z.1‖^2 + ‖z.2‖^2

omit [CompleteSpace V] [CompleteSpace H] in
theorem MaximalBound.unique (h : MaximalBound i a b) (hab : a ≤ b)
    {z : Data V H a b} {w u : ℝ → V} {d e : Force H a b}
    (hw : StrongSolution i a b z.1 z.2 w d) (hu : StrongSolution i a b z.1 z.2 u e) :
    EqOn w u (Icc a b) ∧ d = e := by
  have hz : StrongSolution i a b (z-z).1 (z-z).2 (w-u) (d-e : Force H a b) :=
    change_representatives hab (hw.sub hu) (fun _ _ => rfl)
      (Lp.coeFn_sub z.2 z.2).symm (Lp.coeFn_sub d e).symm
  obtain ⟨h₁,h₂⟩ := h (z := z-z) hz
  simp only [sub_self,Prod.fst_zero,Prod.snd_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero] at h₁ h₂
  exact ⟨fun t ht => sub_eq_zero.mp (norm_eq_zero.mp ((sq_nonpos_iff _).mp (h₁ t ht))),
    sub_eq_zero.mp (norm_eq_zero.mp ((sq_nonpos_iff _).mp h₂))⟩

theorem build_flow (hc : IsCompactOperator i) (hi : Function.Injective i) (hab : a ≤ b)
    (h : MaximalBound i a b) : Nonempty (LinearFlow i a b) := by
  have he (z : Data V H a b) : ∃ (W : C(Icc a b,V)) (d : Force H a b),
      StrongSolution i a b z.1 z.2 (path hab W) d := by
    obtain ⟨u,d,hs⟩ := solve hc hi hab z.1 (Lp.memLp z.2)
    let W : C(Icc a b,V) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hs.continuous⟩
    exact ⟨W,hs.rate.toLp d,change_representatives hab hs
      (fun t ht => (path_apply hab W ht).symm) .rfl hs.rate.coeFn_toLp.symm⟩
  choose W d hs using he
  have hsub (x y : Data V H a b) : W (x-y) = W x - W y ∧ d (x-y) = d x - d y := by
    have hf : StrongSolution i a b (x-y).1 (x-y).2 (path hab (W x) - path hab (W y))
        (d x - d y : Force H a b) :=
      change_representatives hab ((hs x).sub (hs y)) (fun _ _ => rfl)
        (Lp.coeFn_sub x.2 y.2).symm (Lp.coeFn_sub (d x) (d y)).symm
    obtain ⟨hw,hd⟩ := h.unique hab (z := x-y) (hs (x-y)) hf
    refine ⟨ContinuousMap.ext fun t => ?_,hd⟩
    have hp := hw t.property
    rw [Pi.sub_apply,path_apply _ _ t.property,path_apply _ _ t.property,
      path_apply _ _ t.property] at hp
    exact hp
  have hw (z : Data V H a b) : ‖W z‖ ≤ 2 * ‖z‖ := by
    refine ((W z).norm_le (by positivity)).mpr fun t => ?_
    have hb := (h (z := z) (hs z)).1 t t.property
    rw [path_apply _ _ t.property] at hb
    exact bound_prod z _ hb
  obtain ⟨A,hA,hA'⟩ := linear_of_sub W (fun x y => (hsub x y).1) hw
  obtain ⟨B,hB,hB'⟩ := linear_of_sub d (fun x y => (hsub x y).2)
    (fun z => bound_prod z _ (h (z := z) (hs z)).2)
  refine ⟨⟨hab,A,B,hA,hB,fun z => ?_⟩⟩
  rw [hA',hB']
  exact hs z

end NavierStokes.Strong
