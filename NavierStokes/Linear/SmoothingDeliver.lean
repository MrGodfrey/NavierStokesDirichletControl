module

public import NavierStokes.Linear.SmoothingBudget
public import NavierStokes.Linear.SmoothingControl
public import NavierStokes.Iteration.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The one-step estimate on a translated physical window -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Osc Pressure Real
open Stress.BoxVolume
variable {D : Domain 2} {a h r σ δ B : ℝ} {d k : ℕ} {S K : Set (Point 2)}
    {G : Background 2} {x : D.VGraph}
    {f : Fin 2 → Smooth (SpaceTime 2)} {p : Smooth (SpaceTime 2)}
    {W : Fin 4 → Wave D (Ioo a (a+3*h/4)) S 0}

open Iteration Iteration.Mode

def PlanarStep (v : D.Path) (S : Set (Point 2)) (a h : ℝ) (m : ℕ) (x : D.VGraph)
    (H Z : ℝ) : Prop :=
  ∃ (ζ : SpaceTime 2 → ℝ) (u : D.Path) (y : D.VGraph),
    D.LerayHopf (v a + D.VEmbed x) (scalarForce (axis 0) ζ) u a (a+h) ∧
    InteriorControl S a (a+h) ζ ∧ Full m ζ H ∧
    (∀ t ∈ Ioc a (a+h), D.SmallH1 (u t - v t) (2*H)) ∧
    u (a+h) = v (a+h) + D.VEmbed y ∧ ‖y‖ ≤ Z

theorem PlanarStep.shift {v : D.Path} {m : ℕ} {H Z : ℝ}
    (hs : PlanarStep v S a h m x H Z) (b : ℝ) :
    PlanarStep (translated v b) S (a-b) h m x H Z := by
  obtain ⟨ζ,u,y,hu,hζ,hb,hw,he,hy⟩ := hs
  have hr := hu.shift (-b)
  have hz := hζ.shift (-b)
  have ht : a+h + -b = a-b+h := by ring
  rw [ht,← sub_eq_add_neg] at hr hz
  refine ⟨shiftField (-b) ζ,fun t => u (t- -b),y,?_,hz,?_,?_,?_,hy⟩
  · rw [translated,sub_add_cancel]
    exact hr
  · have e : shiftField (-b) ζ = fun z : SpaceTime 2 => ζ (z-(-b,0)) := by
      funext z
      change ζ (z.1- -b,z.2) = ζ (z.1- -b,z.2-0)
      rw [sub_zero]
    rw [e]
    intro z l hl
    rw [iteratedFDeriv_comp_sub]
    exact hb _ l hl
  · intro t ht
    simp only [sub_neg_eq_add,translated]
    exact hw (t+b) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simp only [translated,sub_neg_eq_add,show a-b+h+b = a+h by ring]
  exact he

theorem monotone_radius {R T : ℝ} {F : NavierStokes.Force 2} {u : ℝ → D.VGraph}
    {e : D.Path} (hc : SmoothControl D G K a h x σ R F u e)
    (hs : 0 < σ) (hr : R ≤ T) : SmoothControl D G K a h x σ T F u e := by
  refine ⟨hc.smooth,hc.support,fun j z => (hc.derivatives j z).trans
    (mul_le_mul_of_nonneg_left hr (mul_nonneg (coeff_nonneg _ _) (by positivity))),
    hc.load.trans hr,hc.solve,fun t ht => (hc.form t ht).trans hr,fun t ht =>
    (hc.last t ht).trans (mul_le_mul_of_nonneg_right hr hs.le)⟩

theorem smooth_window (G : Background 2) (hS : D.IsInteriorControl S) (s t : ℝ) :
    ∃ K : Set (Point 2), IsCompact K ∧ K ⊆ S ∧
    ∃ c J : ℝ, c ∈ Ioc 0 1 ∧ 1 ≤ J ∧
      ∀ {a h r : ℝ}, s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → ∀ x : D.VGraph, ‖x‖ ≤ r →
      ∀ σ : ℝ, σ ∈ Ioc 0 (c*h) →
      ∃ F v e, SmoothControl D G K a h x σ (Real.exp (J*(h⁻¹)^4)*r) F v e := by
  obtain ⟨K,hk,hi,c,J,hc,hj,H⟩ := smooth_interior G planeDim hS s t
  refine ⟨K,hk,hi,c,J,⟨hc.1,by linarith [hc.2]⟩,hj,?_⟩
  intro a h r ha hb hh x hx σ hs
  obtain ⟨F,v,e,hF⟩ := H a h ha hb hh x σ hs.1 hs.2
  refine ⟨F,v,e,monotone_radius hF hs.1 ?_⟩
  rw [inv_pow]
  exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le

theorem planar_step {l u : Fin 2 → ℝ} {s t : ℝ} {v : D.Path}
    (hlr : ∀ i, l i < u i) (hQ : D.IsInteriorControl (region l u))
    (hav : Available D planeDim v G s t) (hgap : StrongGap D G (region l u) s t) (m : ℕ) :
    ∃ p C : ℝ, 0 < p ∧ 1 ≤ C ∧
      ∀ a h r : ℝ, s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → r ∈ Ioo 0 1 →
        gain C h r (1/8) ≤ 1 → ∀ x : D.VGraph, ‖x‖ ≤ r →
        PlanarStep v (region l u) a h m x (gain C h r (1/8)) (gain C h r (1+p)) := by
  obtain ⟨K,hK,hi,c,J,hc,hJ,H⟩ := smooth_window G hQ s t
  obtain ⟨d,L,ε,hL,hε,approx⟩ := hgap
  let k := pulseOrder m
  let d' := max d (k+2)
  obtain ⟨N,T,hT,fields⟩ := planar_data hlr hQ hK hi d' k (le_max_right _ _) hJ
  obtain ⟨Y,hY⟩ := wave_gain D G planeDim s t k
  obtain ⟨C,hC,hb⟩ := planar_budget Y D m N hc hT J hL hε
  refine ⟨plane.p (order m) N,C,plane.p_pos _ _,hC,?_⟩
  intro a h r ha ht hh hr hsmall x hx
  let B := plane.amp (order m) N c T h r
  let δ := plane.delta (order m) r
  let σ := plane.sigma (order m) N c h r
  obtain ⟨hδ,hδε,hσ,hh',hB,h₉,h₂,hx₀,hctl,hend⟩ := hb h r hh hr hsmall
  obtain ⟨F,y,e,hF⟩ := H ha ht hh x hx σ hσ
  have hfields := fields hh hr.1 hσ.1 (hσ.2.trans hh') hF
  dsimp only at hfields
  rw [← amp_size] at hfields
  obtain ⟨W,p,hw,hj⟩ := hfields
  let f := columns hF.smooth
  have hm : m+2 ≤ d' := (Nat.add_le_add_right (pulseOrder_ge m) 2).trans (le_max_right _ _)
  obtain ⟨hc₀,hb₀⟩ := hw.control hm hh hδ hB hctl
  have hO := oscillating_continuous tones δ W f p
  have hbody : ‖body D hO a (a+h)‖ ≤ 1 := by
    apply le_trans _ hsmall
    exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans hb₀
  have hab : a < a+h := lt_add_of_pos_right _ hh.1
  obtain ⟨U,w,dw,Q,hu,hv,hp,hg⟩ := hav ha hab ht hO (hx.trans hr.2.le) hbody
  obtain ⟨h₃,h₄⟩ := approx ha ht hh hB hδ hδε h₉ (hw.lower (le_max_left _ _))
    (hx.trans h₂) hbody hp hg
  have hgn : 0 ≤ gap B δ L * h⁻¹ := by
    have h₀ := hh.1
    have h₁ : 0 ≤ B := hB.1
    unfold gap
    positivity
  have hsm : SmoothControl D G K a h x σ (exp (J*(h⁻¹)^4)*r) (assemble f).uncurry y e := by
    have heq : (assemble f).uncurry = F := rfl
    rw [heq]
    exact hF
  have hz := hY ha ht hh tones_injective tones_pos hδ.1 hB.1 hB.1 hgn
    hsm hw.source hw.pressure hw.cancel hj hp hg h₃ h₄
  rw [Fintype.card_fin] at hz
  refine ⟨(scalarBody tones W δ f p).val,U,w (a+h),hu,hw.support hh.1 _,hc₀,?_,
    hv _ (right_mem_Icc.mpr hab.le),hz.trans hend⟩
  intro q hq
  rw [hv q (Ioc_subset_Icc_self hq),add_sub_cancel_left]
  refine ⟨(w q).val.snd,(w q).property.1.1,?_⟩
  change ‖w q‖ < _
  have hs := hp.stable q (Ioc_subset_Icc_self hq)
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)] at hs
  refine (hs.trans (max_le ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans hx₀) hb₀)).trans_lt ?_
  have h₅ : 0 < gain C h r (1/8) := by have := hr.1; unfold gain; positivity
  linarith only [h₅]

theorem planar_rule {l u : Fin 2 → ℝ} {s t : ℝ} {v : D.Path}
    (hlr : ∀ i, l i < u i) (hQ : D.IsInteriorControl (region l u))
    (hav : Available D planeDim v G s t) (hgap : StrongGap D G (region l u) s t) :
    ∃ p C : ℕ → ℝ, (∀ m, 0 < p m) ∧
      GainRule (translated v s) (region l u) (t-s) p C (scalarEquation D (axis 0)) := by
  choose p C hp _ H using planar_step hlr hQ hav hgap
  refine ⟨p,C,hp,?_⟩
  intro a h m r x ha hh hu hb hr hr' hs hx
  have hz := H m (a+s) h r (by linarith) (by linarith) ⟨hh,hu⟩ ⟨hr,hr'⟩ hs x hx
  have ht := hz.shift s
  rw [add_sub_cancel_right] at ht
  obtain ⟨ζ,w,y,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht
  exact ⟨ζ,w,y,h₁,h₂,fun k hk z _ => h₃ z k hk,h₄,h₅,h₆⟩

end Smoothing
end NavierStokes.Linear
