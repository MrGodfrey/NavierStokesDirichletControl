module

public import NavierStokes.BoundaryDirection.MixedSize
public import NavierStokes.BoundaryLocal.GraphPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Recombination of the corrected momentum and recovery of pressure. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}


variable {z : ℝ → D.gradientGraph (Point d)} {p q : ℝ → D.Bulk ℝ}

def MixedAt (D : Domain d) (z : D.gradientGraph (Point d)) (w : D.VGraph)
    (r : D.Velocity) : Prop :=
  ∃ A B C : D.Velocity, r = A+B+C ∧
    (∀ᵐ x ∂D.bulk, A x = ∑ j, D.VEmbed w x j • w.val.snd j x) ∧
    (∀ᵐ x ∂D.bulk, B x = ∑ j, D.VEmbed w x j • z.val.snd j x) ∧
    (∀ᵐ x ∂D.bulk, C x = ∑ j, D.H1Embed z x j • w.val.snd j x)

omit [NeZero d] in
theorem feedback_mixed (hd : d=2 ∨ d=3)
    (hz : ∀ᵐ t ∂timeMeasure a b, D.vectorSobolevEmbed 2 (Z t) = D.H1Embed (z t))
    (hw : ∀ᵐ t ∂timeMeasure a b, D.vectorSobolevEmbed 2 (W t) = D.massInclusion (w t)) :
    ∀ᵐ t ∂timeMeasure a b, MixedAt D (z t) (w t) (feedback D hd Z W w t) := by
  filter_upwards [hz,hw] with t ht hu
  let v := D.toH1Graph (w t)
  let A := Entry.advect D hd (W t) v
  let B := Entry.stretch D hd (Z t) v
  let C := Entry.advect D hd (Z t) v
  refine ⟨A,B,C,?_,?_,?_,?_⟩
  · change C+B+A=A+B+C
    abel
  · have h := Entry.advect_ae D hd (W t) v
    rw [hu] at h
    exact h
  · exact Entry.stretch_ae D hd (Z t) v (by rw [ht]; exact (z t).property)
  · have h := Entry.advect_ae D hd (Z t) v
    rw [ht] at h
    exact h

def SelfAt (D : Domain d) (z : D.gradientGraph (Point d)) (r : D.Velocity) :=
  ∀ᵐ x ∂D.bulk, r x = ∑ j, D.H1Embed z x j • z.val.snd j x

omit [NeZero d] in
theorem MixedAt.combine {z : D.gradientGraph (Point d)} {w : D.VGraph} {u r : D.Velocity}
    (h : MixedAt D z w r) (hu : SelfAt D z u) :
    SelfAt D (z+D.toH1Graph w) (u+r) := by
  obtain ⟨A,B,C,rfl,hA,hB,hC⟩ := h
  unfold SelfAt at hu ⊢
  rw [map_add]
  have hz : D.H1Embed (D.toH1Graph w) = D.VEmbed w := rfl
  rw [hz]
  filter_upwards [hu,hA,hB,hC,Lp.coeFn_add u (A+B+C),Lp.coeFn_add (A+B) C,
    Lp.coeFn_add A B,Lp.coeFn_add (D.H1Embed z) (D.VEmbed w),
    ae_all_iff.mpr fun j => Lp.coeFn_add (z.val.snd j) (w.val.snd j)]
    with x hx ha hb hc h1 h2 h3 h4 h5
  have he (j) : (z+D.toH1Graph w).val.snd j x = z.val.snd j x + w.val.snd j x := h5 j
  simp only [h1,h2,h3,h4,Pi.add_apply,hx,ha,hb,hc,PiLp.add_apply,he,add_smul,smul_add,
    Finset.sum_add_distrib]
  abel

omit [NeZero d] in
theorem MomentumAt.sum {v w : D.Jet (Point d)} {p q : D.Bulk ℝ} {r s x y : D.Velocity}
    {t : ℝ} (hu : MomentumAt D G t v r p x) (hw : MomentumAt D G t w s q y) :
    MomentumAt D G t (v+w) (r+s) (p+q) (x+y) := by
  intro u
  have h₁ := hu u
  have h₂ := hw u
  rw [show (v+w).snd = v.snd+w.snd from rfl,map_add]
  simp only [inner_add_left,inner_sub_left] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

structure Nonlinear (D : Domain d) (G : Background d) (a b : ℝ)
    (z : ℝ → D.gradientGraph (Point d)) (e : D.Path) (p : ℝ → D.Bulk ℝ) : Prop where
  pressure : MemLp p 2 (timeMeasure a b)
  equation : ∀ᵐ t ∂timeMeasure a b, ∃ c : D.Velocity,
    SelfAt D (z t) c ∧ MomentumAt D G t (z t).val (e t) (p t) (-c)

theorem momentum_corrected {r F : D.Path}
    (hp : MemLp p 2 (timeMeasure a b))
    (hz : ∀ᵐ t ∂timeMeasure a b, ∃ c : D.Velocity,
      SelfAt D (z t) c ∧ MomentumAt D G t (z t).val (u t) (p t) (F t-c))
    (hw : Solution D.massInclusion (G.forward D) a b 0 f w e)
    (hf : MemLp f 2 (timeMeasure a b))
    (hr : ∀ᵐ t ∂timeMeasure a b, MixedAt D (z t) (w t) (r t))
    (he : f =ᵐ[timeMeasure a b] -F-r) :
    ∃ q, Nonlinear D G a b (z+D.toH1Graph ∘ w) (u+e) q := by
  obtain ⟨q,hq,hm⟩ := momentum_of_solution hw hf
  refine ⟨_,hp.add hq,?_⟩
  filter_upwards [hz,hm,hr,he] with t ht hq hr he
  obtain ⟨c,hc,h⟩ := ht
  have hx := h.sum hq
  rw [he,Pi.sub_apply,Pi.neg_apply,show F t-c+(-F t-r t) = -(c+r t) by abel] at hx
  exact ⟨_,hr.combine hc,hx⟩

end NavierStokes.Linear.Boundary
