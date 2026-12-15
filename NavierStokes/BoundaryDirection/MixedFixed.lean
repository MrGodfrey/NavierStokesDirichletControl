module

public import NavierStokes.BoundaryDirection.MixedLoad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}


open Metric
private theorem contract {X : Type} [NormedAddCommGroup X] [CompleteSpace X]
    (A : X → X) (h0 : ‖A 0‖ ≤ R)
    (hA : ∀ x y, ‖x‖ ≤ 2*R → ‖y‖ ≤ 2*R → ‖A x - A y‖ ≤ 1/2 * ‖x-y‖) :
    ∃ x, ‖x‖ ≤ 2*R ∧ A x = x := by
  let U := closedBall (0 : X) (2*R)
  have hr := (norm_nonneg _).trans h0
  have hzero : ‖(0:X)‖ ≤ 2*R := by rw [norm_zero]; positivity
  have hm : MapsTo A U U := by
    intro x hx
    have hx' := mem_closedBall_zero_iff.mp hx
    have h := hA x 0 hx' hzero
    rw [sub_zero] at h
    apply mem_closedBall_zero_iff.mpr
    linarith only [h,hx',h0,norm_sub_norm_le (A x) (A 0)]
  let k : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hl : LipschitzOnWith k A U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact hA x y (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)
  have hc : ContractingWith k (hm.restrict A U U) :=
    ⟨by change (1:ℝ)/2 < 1;norm_num,hm.lipschitzOnWith_iff_restrict.mp hl⟩
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint'
    (show IsComplete U from isClosed_closedBall.isComplete) hm hc
    (mem_closedBall_zero_iff.mpr hzero) (edist_ne_top _ _)
  exact ⟨x,mem_closedBall_zero_iff.mp hx,he⟩

private theorem toBound {X : Type} [NormedAddCommGroup X] (x : Lp X 2 (timeMeasure a b))
    (hx : ‖x‖ ≤ R) : TimeBound a b (⇑x) R :=
  ⟨Lp.memLp x,by rw [Lp.toLp_coeFn];exact hx⟩

private theorem ofBound {X : Type} [NormedAddCommGroup X] {x : Lp X 2 (timeMeasure a b)}
    {f : ℝ → X} (h : TimeBound a b f R) (he : ⇑x =ᵐ[timeMeasure a b] f) : ‖x‖ ≤ R := by
  obtain ⟨hm,hb⟩ := h
  rw [show x = hm.toLp _ from Lp.ext (he.trans hm.coeFn_toLp.symm)]
  exact hb

variable (hd : d=2 ∨ d=3)
theorem correction_fixed (hab : a ≤ b) (hl : b-a ≤ 1)
    (hG : BoundedDrift (G.forward D) a b M)
    (hf : TimeBound a b f R) (hz : TimeBound a b Z S)
    (hs : mixedNorm D (Entry.interaction D hd)*S*responseCost D M +
      2*mixedNorm D (selfLoad D hd)*(responseCost D M)^2*(2*R) ≤ 1/2) :
    ∃ (g : D.Path) (w : ℝ → D.VGraph) (e : D.Path) (W : ℝ → D.vectorSobolev 2),
      Response D G a b g w e W ∧ TimeBound a b g (2*R) ∧
      g =ᵐ[timeMeasure a b] f-feedback D hd Z W w := by
  let X := Lp D.Velocity 2 (timeMeasure a b)
  have hw (x : X) : ∃ w e W, Response D G a b (⇑x) w e W := by
    obtain ⟨w,e,h⟩ := Linear.solve D.massInclusion_compact D.massInclusion_injective
      hG.continuous (Lp.memLp x) hab 0
    have hx := toBound x le_rfl
    obtain ⟨W,_,he⟩ := (form_bounds h D.massInclusion_compact D.massInclusion_injective
      hab hl hG (show ‖(0:D.VGraph)‖ ≤ ‖x‖ by simp) hx.mem hx.choose_spec).h2 D
    exact ⟨w,e,W,h,he⟩
  choose w e W h using hw
  let B := fun x : X => feedback D hd Z (W x) (w x)
  have hh (x : X) := (h x).feedback_bound hd hab hl hG (toBound x le_rfl) hz
  let A := fun x : X => (hf.mem.sub (hh x).mem).toLp _
  have hA (x : X) : ⇑(A x) =ᵐ[timeMeasure a b] f-B x :=
    (hf.mem.sub (hh x).mem).coeFn_toLp
  have h0 : ‖A 0‖ ≤ R := by
    have hb : TimeBound a b (B 0) 0 := by
      have hu := hh 0
      simpa [B] using hu
    apply ofBound _ (hA 0)
    exact (hf.sub hb).mono (by simp)
  have hdiff (x y : X) (hx : ‖x‖ ≤ 2*R) (hy : ‖y‖ ≤ 2*R) :
      ‖A x - A y‖ ≤ 1/2 * ‖x-y‖ := by
    have hu := (toBound (y-x) le_rfl).congr (Lp.coeFn_sub y x)
    have hv := (h y).feedback_sub hd (h x) hab hl hG (toBound y hy) (toBound x hx) hu hz
    refine ofBound (hv.mono ?_) ?_
    · rw [norm_sub_rev x y]
      exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    filter_upwards [Lp.coeFn_sub (A x) (A y),hA x,hA y] with t ht hx hy
    rw [ht,Pi.sub_apply,hx,hy,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply]
    unfold B
    abel
  obtain ⟨x,hx,he⟩ := contract A h0 hdiff
  exact ⟨_,_,_,_,h x,toBound x hx,by simpa only [he] using hA x⟩

end NavierStokes.Linear.Boundary
