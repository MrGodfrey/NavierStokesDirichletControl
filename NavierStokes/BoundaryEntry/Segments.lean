module

public import NavierStokes.BoundaryEntry.Correct
public import NavierStokes.BoundaryEntry.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Two splices with one smooth drift and one correction equation -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain Pressure Remainder Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {a b c s t l K L M r η δ : ℝ}
    {u v w : D.Path} {P Q Z : Pair d}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

structure Segment (D : Domain d)
    (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity)
    (a b r η : ℝ) (P : Pair d) : Prop where
  solenoidal : ∀ t ∈ Icc a b, D.SmoothSolenoidal (P.U t)
  solve : ∀ {Z : Pair d} {f : D.Path} {x : D.VGraph},
    (∀ t ∈ Icc a b, Z.SameNear P t) → Cancels D Z a b f → ‖x‖ ≤ r →
    ∃ w e g, Evolution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion N (Z.bg.forward D) a b x f w e g ∧ ∀ t ∈ Icc a b, ‖w t‖ < η

theorem segments (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (a b K M L : ℝ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ {s : ℝ} {u v : D.Path} {P Q : Pair d},
      Link D a s b u v P Q → Track D a b u K M → Track D a s u K r →
      Track D a s v L r → ‖v a - u a‖ ≤ Real.sqrt (s-a)*r →
      Segment D N a b r η (splice P Q a s) := by
  obtain ⟨r,hr,h⟩ := solve hd hn a b K M L hη
  exact ⟨r,hr,fun {_ _ _ _ _} hl hu hu' hv hg =>
    ⟨fun _ ht => hl.solenoidal ht,fun hz hf hx => h hl hz hf hu hu' hv hg hx⟩⟩

omit [NeZero d] in
theorem Pair.SameNear.trans (h : Z.SameNear P t) (k : P.SameNear Q t) :
    Z.SameNear Q t := by
  filter_upwards [h,k] with y hy hy' using ⟨hy.1.trans hy'.1,hy.2.trans hy'.2⟩

def double (P Z Q : Pair d) (a s b l : ℝ) := splice Q (splice Z P a s) b l

omit [NeZero d] in
theorem double_left (P Z Q : Pair d) (hb : b < l) (ht : t ≤ b) :
    (double P Z Q a s b l).SameNear (splice Z P a s) t :=
  splice_left _ _ hb (by linarith)

omit [NeZero d] in
theorem double_right (P Z Q : Pair d) (ha : a < s) (hs : s ≤ b) (ht : b ≤ t) :
    (double P Z Q a s b l).SameNear (splice Q Z b l) t := by
  filter_upwards [splice_right Z P ha (show a+2*(s-a)/3 < t by linarith)] with y hy
  exact ⟨congrArg (fun z => weight b l y • (z-Q.U y) + Q.U y) hy.1,
    congrArg (fun z => weight b l y • (z-Q.p y) + Q.p y) hy.2⟩

/-- The equation holds on a strictly larger closed interval. No restriction
on the wall values on the extra intervals is needed. -/
def Margin (D : Domain d) (a b : ℝ) (Y : Pair d) : Prop :=
  ∃ i < a, ∃ j > b, ∀ y ∈ Icc i j, Y.ExactAt D y

theorem two_corrections_margin (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hab : a < s) (hs : s ≤ b) (hb : b < l)
    (hl : l < t) (ht : t < c) (hr : 0 < r)
    (hp : ∀ y ∈ Icc a s, P.ExactAt D y)
    (h₁ : Segment D N a b r δ (splice Z P a s))
    (h₂ : Segment D N b c δ η (splice Q Z b l)) :
    let X := double P Z Q a s b l
    ∃ Y : Pair d, ∃ z : D.VGraph, ‖z‖ < η ∧
      (∀ y ∈ Icc (a+(s-a)/4) t,
        Y.ExactAt D y ∧ EqOn (Y.U y) (X.U y) (frontier D.carrier)) ∧
      Y.U (a+(s-a)/4) =ᵐ[D.bulk] P.U (a+(s-a)/4) ∧
      (⇑(D.VEmbed z) =ᵐ[D.bulk] fun x => Y.U t x - Q.U t x) ∧ Margin D (a+(s-a)/4) t Y := by
  intro X
  let j := a+(s-a)/4
  have hj : j ∈ Icc a b := by unfold j;constructor <;> linarith
  have hj' : j < t := by linarith only [hj.2,hb,hl]
  have hac : a ≤ b := hab.le.trans hs
  have hbc : b ≤ c := by linarith
  have hx (y) (hy : y ∈ Icc a b) : X.SameNear (splice Z P a s) y :=
    double_left P Z Q hb hy.2
  have hy (y) (ht : y ∈ Icc b c) : X.SameNear (splice Q Z b l) y :=
    double_right P Z Q hab hs ht.1
  obtain ⟨F,hF,hf,hf'⟩ := load D X a c
  obtain ⟨w,e,g,hw,hw'⟩ := h₁.solve hx (hf'.restrict le_rfl hbc)
    (show ‖(0 : D.VGraph)‖ ≤ r by simpa using hr.le)
  obtain ⟨v,k,m,hv,hv'⟩ := h₂.solve hy (hf'.restrict hac le_rfl)
    (hw' b (right_mem_Icc.mpr hac)).le
  have he := hw.join hv hac hbc
  have hX (y) (h : y ∈ Icc a c) : D.SmoothSolenoidal (X.U y) := by
    rcases le_total y b with h' | h'
    · rw [(hx _ ⟨h.1,h'⟩).velocity]
      exact h₁.solenoidal _ ⟨h.1,h'⟩
    rw [(hy _ ⟨h',h.2⟩).velocity]
    exact h₂.solenoidal _ ⟨h',h.2⟩
  have short (y) (h : y ∈ Icc a j) : X.SameNear P y :=
    (hx y ⟨h.1,h.2.trans hj.2⟩).trans (splice_left Z P hab
      (show y < a+(s-a)/3 by unfold j at h; linarith only [hab,h.2]))
  have hw₀ := zero_on hn hw (hf'.restrict le_rfl hbc) hj (fun y h =>
    (short _ h).exactAt (hp _ ⟨h.1,by unfold j at h;linarith only [h.2,hab]⟩))
  obtain ⟨i,hai,hij⟩ := exists_between (show a < j by unfold j;linarith)
  obtain ⟨o,hto,hoc⟩ := exists_between ht
  obtain ⟨Y,hY'⟩ := correct (hF := hF) hd hn ha hai hoc hX hf he
  have hY (y) (hy : y ∈ Icc j t) := hY' y (Icc_subset_Icc hij.le hto.le hy)
  have htm : t ∈ Icc b c := ⟨(hb.trans hl).le,ht.le⟩
  refine ⟨Y,v t,hv' _ htm,fun y h => ⟨(hY y h).1,(hY y h).2.1⟩,?_,?_,
    i,hij,o,hto,fun y h => (hY' y h).1⟩
  · have hz := (hY j (left_mem_Icc.mpr hj'.le)).2.2
    rw [joinPath_left hj.2,hw₀,map_zero,(short j (right_mem_Icc.mpr hj.1)).velocity] at hz
    filter_upwards [hz,Lp.coeFn_zero (Point d) 2 D.bulk] with x he' hz'
    exact sub_eq_zero.mp (he'.symm.trans hz')
  have hm := (hY t (right_mem_Icc.mpr hj'.le)).2.2
  rw [joinPath_right (hb.trans hl),(hy t htm).velocity,
    (splice_right Q Z hb (show b+2*(l-b)/3 < t by linarith)).velocity] at hm
  exact hm

theorem two_corrections (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hab : a < s) (hs : s ≤ b) (hb : b < l)
    (hl : l < t) (ht : t < c) (hr : 0 < r)
    (hp : ∀ y ∈ Icc a s, P.ExactAt D y)
    (h₁ : Segment D N a b r δ (splice Z P a s))
    (h₂ : Segment D N b c δ η (splice Q Z b l)) :
    let X := double P Z Q a s b l
    ∃ Y : Pair d, ∃ z : D.VGraph, ‖z‖ < η ∧
      (∀ y ∈ Icc (a+(s-a)/4) t,
        Y.ExactAt D y ∧ EqOn (Y.U y) (X.U y) (frontier D.carrier)) ∧
      Y.U (a+(s-a)/4) =ᵐ[D.bulk] P.U (a+(s-a)/4) ∧
      ⇑(D.VEmbed z) =ᵐ[D.bulk] fun x => Y.U t x - Q.U t x := by
  obtain ⟨Y,z,hz,hY,hstart,hend,_⟩ :=
    two_corrections_margin hd hn ha hab hs hb hl ht hr hp h₁ h₂
  exact ⟨Y,z,hz,hY,hstart,hend⟩

end NavierStokes.Linear.Boundary.Entry
