module

public import NavierStokes.BoundaryDirection.LinearMomentum
import Mathlib.Tactic.Abel

/-!
# Addition of zero-residual wall trajectories

The wall representative is smooth. Its zero-trace complement, the actual pressure and the strong norm are recorded separately.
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

structure WallEvolution (D : Domain d) (B A : Background d) (a b : ℝ) (x : D.VGraph)
    (v : ℝ → D.VGraph) (e : D.Path) (S : ℝ) : Prop where
  initial : totalJet D A v a = D.toH1Graph x
  state : StrongState D a b (totalJet D A v) e S
  div : ∀ t, D.DivFree (D.H1Embed (totalJet D A v t))
  pressure : ∃ p : ℝ → D.Bulk ℝ, MemLp p 2 (timeMeasure a b) ∧
    ∀ᵐ t ∂timeMeasure a b, MomentumAt D B t (totalJet D A v t).val (e t) (p t) 0

variable {B A F : Background d} {x y : D.VGraph} {u v : ℝ → D.VGraph} {e s : D.Path} {S : ℝ}

def combined (A F : Background d) : Background d :=
  ⟨A.field + F.field,A.smooth.add F.smooth⟩

theorem bodyJet_combined (D : Domain d) (A F : Background d) (t : ℝ) :
    bodyJet D (combined A F) t = bodyJet D A t + bodyJet D F t := by
  apply D.H1Embed_injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (D.H1Embed (bodyJet D A t)) (D.H1Embed (bodyJet D F t)),
    (bodyJet_rep D (combined A F) t).2.1,(bodyJet_rep D A t).2.1,(bodyJet_rep D F t).2.1]
    with z hz hh ha hf
  exact hh.trans (((congrArg₂ (·+·) ha hf).symm).trans hz.symm)

theorem total_combined (D : Domain d) (A F : Background d) (u v : ℝ → D.VGraph) :
    totalJet D (combined A F) (u+v) = totalJet D A u + totalJet D F v := by
  funext t
  simp only [totalJet,bodyJet_combined,Pi.add_apply,map_add]
  abel

theorem WallEvolution.add (h : WallEvolution D B A a b x u e R)
    (g : WallEvolution D B F a b y v s S) :
    WallEvolution D B (combined A F) a b (x+y) (u+v) (e+s) (R+S) := by
  constructor <;> rw [total_combined]
  · rw [Pi.add_apply,h.initial,g.initial,map_add]
  · exact h.state.add g.state
  · intro t
    rw [Pi.add_apply,map_add]
    exact (D.solenoidal D.carrier).add_mem (h.div t) (g.div t)
  obtain ⟨p,hp,h₁⟩ := h.pressure
  obtain ⟨q,hq,h₂⟩ := g.pressure
  refine ⟨p+q,hp.add hq,?_⟩
  filter_upwards [h₁,h₂] with t ht hs
  have he := momentum_add ht hs
  rw [add_zero] at he
  exact he

theorem total_trace [NeZero d] (D : Domain d) (A : Background d) (v : ℝ → D.VGraph) (t : ℝ) :
    ∃ z : D.Wall (Point d), D.HasTrace (D.H1Embed (totalJet D A v t)) z ∧
      ⇑z =ᵐ[D.surface] fun y => A.field (t,y) := by
  obtain ⟨z,hz,he⟩ := trace_of_closed_smooth (A.slice_smooth t).contDiffOn
    (bodyJet_rep D A t).2.1.symm
  have ht := hz.add (D.VEmbed_mem (v t)).2.zero_trace
  rw [add_zero] at ht
  exact ⟨z,ht,he⟩

theorem total_off (D : Domain d) (v : ℝ → D.VGraph) (h : ∀ x, A.field (t,x) = 0) :
    totalJet D A v t = D.toH1Graph (v t) := by
  rw [totalJet,body_off D h,zero_add]

end NavierStokes.BoundaryDirection
