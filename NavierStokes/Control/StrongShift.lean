module

public import NavierStokes.Control.Drive
public import NavierStokes.Equations.ShiftMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Free extension at a prepared endpoint

Time translations use the original representatives. Strong trajectories
are joined in the form space, retaining the common endpoint.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Strong

open Stokes Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t r ε : ℝ} {x y : V}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}

theorem Solution.rest (i : V →L[ℝ] H) (N : V →L[ℝ] H →L[ℝ] H) (a b : ℝ) :
    Solution i N a b 0 0 0 0 0 := by
  refine ⟨rfl,continuousOn_const,MemLp.zero,MemLp.zero,fun t _ => ?_,?_,?_⟩
  · simp
  · filter_upwards with t
    simp
  · filter_upwards with t
    simp

theorem Solution.translate (h : Solution i N a b x f w d g) (c : ℝ) :
    Solution i N (a+c) (b+c) x (fun t => f (t-c)) (fun t => w (t-c))
      (fun t => d (t-c)) (fun t => g (t-c)) := by
  have h₁ : MapsTo (fun t => t-c) (Icc (a+c) (b+c)) (Icc a b) :=
    fun _ ht => (TimeShift.mem_Icc c).mpr ht
  refine ⟨by rw [add_sub_cancel_right,h.initial],
    h.continuous.comp (continuous_id.sub continuous_const).continuousOn h₁,
    TimeShift.memLp c h.rate,TimeShift.memLp c h.elliptic,?_,
    TimeShift.ae c h.adjoint,TimeShift.ae c h.equation⟩
  intro t ht
  have he : (∫ r in Ioc (a+c) (t-c+c), d (r-c)) = ∫ r in Ioc a (t-c), d r :=
    (TimeShift.preserves_Ioc c a (t-c)).integral_comp' d
  rw [sub_add_cancel] at he
  rw [he,h.primitive _ (h₁ ht)]

theorem Solution.replace_force {f' : ℝ → H} (h : Solution i N a b x f w d g)
    (he : f =ᵐ[timeMeasure a b] f') : Solution i N a b x f' w d g := by
  refine ⟨h.initial,h.continuous,h.rate,h.elliptic,h.primitive,h.adjoint,?_⟩
  filter_upwards [h.equation,he] with t ht hf
  rw [← hf]
  exact ht

theorem Solution.append {u : ℝ → V} {v q : ℝ → H}
    (h : Solution i N a t x f w d g) (k : Solution i N t b (w t) f u v q)
    (ha : a ≤ t) (hb : t ≤ b) :
    Solution i N a b x f (joinPath t w u) (joinPath t d v) (joinPath t g q) :=
  ((Evolution.of_solution h).join (Evolution.of_solution k) ha hb).to_solution

theorem Relative.free_next (hn : Relative i N) (hc : IsCompactOperator i)
    (hi : Function.Injective i) (a : ℝ) (x : V) :
    ∃ b : ℝ, a < b ∧ ∃ w r g, Solution i N a b x 0 w r g := by
  obtain ⟨T,hT,h⟩ := hn.exists_solution hc hi (norm_nonneg x)
  have ha : a < a+T/2 := lt_add_of_pos_right a (half_pos hT)
  obtain ⟨u,v,p,hu,_⟩ := h ha.le (by linarith) x (f := 0) MemLp.zero le_rfl
    (by simp)
  exact ⟨_,ha,u,v,p,hu⟩

end NavierStokes.Strong

namespace NavierStokes.Domain

open Strong

variable {d : ℕ} {D : Domain d} {x : D.VGraph}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

theorem prepared_zero (D : Domain d) (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity) :
    D.Prepared N 0 :=
  ⟨0,1,zero_lt_one,0,0,0,0,Solution.rest _ _ _ _,rfl⟩

theorem Prepared.before (h : D.Prepared N x) (q : ℝ) :
    ∃ s : ℝ, s < q ∧ ∃ y w r g,
      Solution (V := D.VGraph) (H := D.Velocity) D.VEmbed N s q y 0 w r g ∧ w q = x := by
  obtain ⟨s,t,hst,y,w,r,g,hw,hx⟩ := h
  have he := hw.translate (q-t)
  rw [show t+(q-t) = q by linarith] at he
  exact ⟨s+(q-t),by linarith,y,_,_,_,he,by change w (q-(q-t)) = x; rwa [sub_sub_cancel]⟩

theorem Prepared.window (h : D.Prepared N x)
    (hr : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (q : ℝ) :
    ∃ s t : ℝ, s < q ∧ q < t ∧ ∃ y w r g,
      Solution (V := D.VGraph) (H := D.Velocity) D.VEmbed N s t y 0 w r g ∧ w q = x := by
  obtain ⟨s,hs,y,w,r,g,hw,hx⟩ := h.before q
  obtain ⟨t,ht,u,v,p,hu⟩ := hr.free_next D.VEmbed_isCompactOperator D.VEmbed_injective q (w q)
  exact ⟨s,t,hs,ht,y,_,_,_,hw.append hu hs.le ht.le,(joinPath_left le_rfl).trans hx⟩

end NavierStokes.Domain
