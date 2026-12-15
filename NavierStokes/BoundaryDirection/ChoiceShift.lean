module

public import NavierStokes.BoundaryDirection.TestingStep
public import NavierStokes.Iteration.Regular
public import NavierStokes.Equations.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time translation of one normal boundary step

The physical scalar boundary function is shifted together with its
bulk trajectory. The ambient extension is shifted by the same amount. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}
open Iteration
variable {Γ Γ₀ J : Set (Point d)} {m : ℕ} {x : D.VGraph} {v : D.Path} {L Z : ℝ}

def WallStep (v : D.Path) (Γ J : Set (Point d)) (a h : ℝ) (m : ℕ) (x : D.VGraph)
    (L Z : ℝ) : Prop :=
  ∃ (g : SpaceTime d → ℝ) (u : D.Path) (y : D.VGraph),
    wallEquation D Γ a (a+h) (v a + D.VEmbed x) g u ∧
    InteriorControl J a (a+h) g ∧
    (∀ q, JetBound m g q L) ∧
    (∀ t ∈ Ioc a (a+h), D.SmallH1 (u t-v t) (2*L)) ∧
    u (a+h) = v (a+h) + D.VEmbed y ∧ ‖y‖ ≤ Z

theorem WallStep.shift (hs : WallStep v Γ J a h m x L Z) (b : ℝ) :
    WallStep (translated v b) Γ J (a-b) h m x L Z := by
  obtain ⟨g,u,y,⟨c,hu,hc⟩,hg,hj,hw,he,hy⟩ := hs
  have hr := hu.shift (-b)
  have hz := hg.shift (-b)
  have ht : a+h + -b = a-b+h := by ring
  rw [ht,← sub_eq_add_neg] at hr hz
  refine ⟨shiftField (-b) g,fun t => u (t- -b),y,⟨fun t => c (t- -b),?_,?_⟩,hz,?_,?_,?_,hy⟩
  · rw [translated,sub_add_cancel]
    exact hr
  · intro t ht
    exact hc _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · have e : shiftField (-b) g = fun z : SpaceTime d => g (z-(-b,0)) := by
      funext z
      change g (z.1- -b,z.2) = g (z.1- -b,z.2-0)
      rw [sub_zero]
    rw [e]
    intro z l hl
    rw [iteratedFDeriv_comp_sub]
    exact hj _ l hl
  · intro t ht
    simp only [sub_neg_eq_add,translated]
    exact hw (t+b) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simp only [translated,sub_neg_eq_add,show a-b+h+b = a+h by ring]
  exact he

theorem NormalStep.deliver (H : NormalStep D G a h x J m L Z)
    (he : wallEquation D Γ a (a+h) (v a + D.VEmbed x) H.g (v+D.H1Embed ∘ H.z))
    (hl : 0 < L) : WallStep v Γ J a h m x L Z := by
  obtain ⟨y,hy,hz⟩ := H.terminal
  refine ⟨H.g,_,y,he,H.control,H.jets,?_,?_,hz⟩
  · intro t ht
    rw [Pi.add_apply,add_sub_cancel_left,Function.comp_apply]
    refine ⟨(H.z t).val.snd,(H.z t).property,?_⟩
    change ‖H.z t‖ < _
    exact (H.strong.h1 t (Ioc_subset_Icc_self ht)).trans_lt (by linarith)
  rw [Pi.add_apply,Function.comp_apply,hy]
  rfl

theorem steps_rule (w : ∀ m : ℕ, ∃ p C : ℝ, 0 < p ∧ 1 ≤ C ∧
    ∀ a h r, s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → r ∈ Ioo 0 1 → gain C h r (1/8) ≤ 1 →
    ∀ x : D.VGraph, ‖x‖ ≤ r → WallStep v Γ J a h m x (gain C h r (1/8)) (gain C h r (1+p))) :
    ∃ p C : ℕ → ℝ, (∀ m, 0 < p m) ∧
      GainRule (translated v s) J (t-s) p C (wallEquation D Γ) := by
  choose p C hp _ H using w
  refine ⟨p,C,hp,?_⟩
  intro a h m r x ha hh hu hb hr hr' hs hx
  have hz := H m (a+s) h r (by linarith) (by linarith) ⟨hh,hu⟩ ⟨hr,hr'⟩ hs x hx
  have ht := hz.shift s
  rw [add_sub_cancel_right] at ht
  obtain ⟨ζ,w,y,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht
  exact ⟨ζ,w,y,h₁,h₂,fun k hk z _ => h₃ z k hk,h₄,h₅,h₆⟩

end NavierStokes.Linear.Boundary
