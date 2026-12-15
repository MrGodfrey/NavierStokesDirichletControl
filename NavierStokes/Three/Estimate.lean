module

public import NavierStokes.Three.Tensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Dual testing up to the silent interval, keeping the wall-layer estimate separate. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

variable {G : Background 3} {h p q L C : ℝ} {U Z f g : D.Path}

def LayerTest (D : Domain 3) (a s : ℝ) (U Z : D.Path) (v : ℝ → D.VGraph) (t : ℝ) :=
  stress (v (reflect a s t)) (Z t) (Z t) - stress (v (reflect a s t)) (U t) (U t)

def LayerTests (D : Domain 3) (G : Background 3) (a h : ℝ) (U Z : D.Path) (L : ℝ) : Prop :=
  ∀ (y : D.VGraph) (v : ℝ → D.VGraph) (l : D.Path), ‖D.massInclusion y‖ = 1 →
    Solution D.massInclusion (G.reversed D a (a+7*h/8)) a (a+7*h/8) y 0 v l →
    Captured a (a+3*h/4) (LayerTest D a (a+7*h/8) U Z v) L

theorem LayerTests.add (hL : LayerTests D G a h U Z L)
    (hU : ProfileTests D G a h f g U C) : ProfileTests D G a h f g Z (C+L) := by
  intro y v l hy hv
  obtain ⟨hi,he⟩ := hU y v l hy hv
  obtain ⟨hj,hb⟩ := hL y v l hy hv
  have hsum : profileTest D a (a+7*h/8) f g Z v =
      (profileTest D a (a+7*h/8) f g U v) + (LayerTest D a (a+7*h/8) U Z v) := by
    funext t
    simp only [Pi.add_apply,profileTest,LayerTest]
    abel
  rw [hsum,integral_add' hi hj]
  exact ⟨hi.add hj,add_le_add he ((le_abs_self _).trans hb)⟩

theorem profile (D : Domain 3) (G : Background 3) (p q : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    ∀ {ι : Type} [Fintype ι] {ν θ : ι → ℝ} {δ A B E : ℝ} {f g z : D.Path}
      {P H U : ι → D.Path} {R : ℝ → D.VGraph →L[ℝ] ℝ},
      Input D a (a+3*h/4) ν θ k A B E f g z P H U R → Phases ν θ δ → 0 ≤ A → 0 ≤ E →
      ProfileTests D G a h f g (modes ν θ U)
        (waveCost 3 (Fintype.card ι) k δ A B (C * (h/8)⁻¹^N) + E*(C * (h/8)⁻¹^N)) := by
  obtain ⟨C,hC,N,hN⟩ := adjoint_time_bound D G p q (k+1)
  obtain ⟨R,hR,M,hM⟩ := adjoint_gradient D G (Or.inr rfl) p q
  refine ⟨C,hC,N,?_⟩
  intro a h ha hb hh ι _ ν θ δ A B E f g z P H U R' hw hν hA hE y v l hy hv
  have ht := hh.1
  have hc := zero_lt_one.trans_le hC
  have hr := zero_lt_one.trans_le hR
  have hs : ContDiffOn ℝ ∞ (v ∘ reflect a (a+7*h/8)) (Ioo a (a+3*h/4)) := by
    apply (hv.time_smooth D.massInclusion_compact D.massInclusion_injective
      (G.reversed_smooth D _ _)).comp
    · exact (contDiff_const.sub contDiff_id).contDiffOn
    intro t h
    unfold reflect
    constructor <;> linarith [h.1,h.2]
  have cap := hw.test hν (by linarith) (by linarith [hh.2]) hA hE (by positivity)
    hs (hN ha hb hh hy hv) (fun t ht => ⟨R*(h/8)⁻¹^M,by positivity,hM ha hb hh hy hv t ht⟩)
  exact ⟨cap.1,(le_abs_self _).trans cap.2⟩

end NavierStokes.Three
