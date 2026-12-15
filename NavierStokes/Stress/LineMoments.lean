module

public import NavierStokes.Stress.LineStationary
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Domain BoxVolume MeasureTheory

variable {d : ℕ} {I : Set ℝ} {Q : Set (Point d)} {D : Domain d}
    {j : Fin d} {U : Set (SpaceTime d)} {f g : Smooth (SpaceTime d)}

theorem Inside.add (hf : Inside U f) (hg : Inside U g) : Inside U (f+g) :=
  ⟨hf.1.add hg.1,(supportedFields U).add_mem hf.2 hg.2⟩

theorem Inside.derivative (hf : Inside U f) (i : Fin d) :
    Inside U ((spatialAxes d).d i f) := by
  have hs : Supported (tsupport f.val) f := Subset.refl _
  exact ⟨(hs.d _ _).compact hf.1,hf.2.d _ _⟩

variable {J : Type*} [Fintype J]

theorem Inside.sum {a : J → Smooth (SpaceTime d)} (h : ∀ l, Inside U (a l)) :
    Inside U (∑ l, a l) := by
  obtain ⟨K,hK,hs,ha⟩ := common_support (fun l => (h l).1) (fun l => (h l).2)
  have hm : Supported K (∑ l, a l) := (supportedFields K).sum_mem fun l _ => ha l
  exact ⟨hm.compact hK,Set.Subset.trans hm hs⟩

def corrected (f : Fin d → Smooth (SpaceTime d)) (w : J → Wave D I Q j)
    (p : Smooth (SpaceTime d)) (i : Fin d) :=
  f i + ∑ l, (w l).F i + (spatialAxes d).d i p

theorem corrected_inside {f : Fin d → Smooth (SpaceTime d)}
    (hf : ∀ i, Inside (I ×ˢ Q) (f i)) (w : J → Wave D I Q j)
    {p : Smooth (SpaceTime d)} (hp : Inside (I ×ˢ Q) p) (i : Fin d) :
    Inside (I ×ˢ Q) (corrected f w p i) :=
  ((hf i).add (Inside.sum fun l => (w l).force i)).add (hp.derivative i)

theorem corrected_eq (f : Fin d → Smooth (SpaceTime d)) (w : J → Wave D I Q j)
    (p : Smooth (SpaceTime d)) (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    assemble (corrected f w p) t x =
      assemble f t x + ∑ l, Domain.meanForce ((w l).A t) x + gradient (atTime p t) x := by
  apply ext_inner_right ℝ
  intro v
  rw [← sum_axis v]
  simp only [inner_sum,real_inner_smul_right,inner_add_left,sum_inner,
    NavierStokes.Potential.inner_axis,atTime_grad]
  apply Finset.sum_congr rfl
  intro i _
  change v i * ev (t,x) (corrected f w p i) = _
  simp only [corrected,map_add,map_sum,fun l => (w l).mean t x hx i]
  rw [mul_add,mul_add,Finset.mul_sum]
  rfl

variable {a b : Fin 2 → ℝ} {P : Domain 2}

theorem sign_pair (hI : IsOpen I) (hQ : P.IsInteriorControl (region a b))
    {g : Smooth (SpaceTime 2)} (hg : Inside (I ×ˢ region a b) g) :
    ∃ A B : Wave P I (region a b) 0,
      ∀ t, (∫ y in P.carrier, ev (t,y) (g + A.F 1 + B.F 1)) = 0 := by
  obtain ⟨H,J,hH,hJ,h₁,h₂⟩ := P.planar_sign_fields hQ
  obtain ⟨K,u,v,hK,hki,hu,hv,_,_,hz⟩ := total_zero hI hQ.2.2 hg.1 hg.2
    (stationaryForce_smooth 0 H 1) (stationaryForce_smooth 0 J 1)
    (stationaryForce_compact 0 H 1) (stationaryForce_compact 0 J 1)
    ((stationaryForce_support 0 H 1).trans hH) ((stationaryForce_support 0 J 1).trans hJ)
    ((stationaryForce_integral 0 H 1).trans h₁) ((stationaryForce_integral 0 J 1).trans h₂)
  obtain ⟨A,_,ha⟩ := external_wave 0 H hK hki hu hH
  obtain ⟨B,_,hb⟩ := external_wave 0 J hK hki hv hJ
  exact ⟨A,B,fun t => by rw [ha,hb];exact hz t⟩

/-- Lemma momentfields. Exactly four waves suffice. -/
theorem momentfields (hab : ∀ i, a i < b i) (hI : IsOpen I)
    (hQ : P.IsInteriorControl (region a b))
    {f : Fin 2 → Smooth (SpaceTime 2)} (hf : ∀ i, Inside (I ×ˢ region a b) (f i)) :
    ∃ (w : Fin 4 → Wave P I (region a b) 0) (p : Smooth (SpaceTime 2)),
      Inside (I ×ˢ region a b) p ∧
      (∀ i, Inside (I ×ˢ region a b) (corrected f w p i)) ∧ corrected f w p 1 = 0 := by
  obtain ⟨A,B,hz⟩ := sign_pair hI hQ (hf 1)
  have hg := ((hf 1).add (A.force 1)).add (B.force 1)
  obtain ⟨K,hK,hs,_,u,v,p,h⟩ := compact_cancellation hab hI hQ.2.2 hg.1 hg.2 (fun t _ => hz t)
  let C := ofVertical hK hs hQ.2.2 h.first (normalized hab hQ.2.2 hK hs h.first)
  let E := ofVertical hK hs hQ.2.2 h.second (normalized hab hQ.2.2 hK hs h.second)
  let w := ![A,B,C,E]
  have hp : Inside (I ×ˢ region a b) p :=
    ⟨h.pressure.compact hK,Set.Subset.trans h.pressure hs⟩
  refine ⟨w,p,hp,corrected_inside hf w hp,?_⟩
  rw [corrected,Fin.sum_univ_four]
  simp only [← add_assoc]
  exact h.balance

end
end NavierStokes.Stress.Line
