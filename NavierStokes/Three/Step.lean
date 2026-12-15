module

public import NavierStokes.Three.Endpoint
public import NavierStokes.Three.Budget
public import NavierStokes.Three.Physical
public import NavierStokes.Three.Law
public import NavierStokes.Linear.SmoothingControl
public import NavierStokes.Iteration.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

open Stress.Smooth
variable {I I' : Set ℝ} {r R h C : ℝ}


open Strong Stokes Pressure Stress.BoxVolume Iteration Iteration.Mode
variable {S K : Set (Point 3)} {G : Background 3} {x : D.VGraph} {σ : ℝ}

def SpatialStep (v : D.Path) (S : Set (Point 3)) (a h : ℝ) (m : ℕ) (x : D.VGraph)
    (H Z : ℝ) : Prop :=
  ∃ (ζ : SpaceTime 3 → ℝ) (u : D.Path) (y : D.VGraph),
    D.LerayHopf (v a + D.VEmbed x) (scalarForce (axis 2) ζ) u a (a+h) ∧
    InteriorControl S a (a+h) ζ ∧ Full m ζ H ∧
    (∀ t ∈ Ioc a (a+h), D.SmallH1 (u t - v t) (2*H)) ∧
    u (a+h) = v (a+h) + D.VEmbed y ∧ ‖y‖ ≤ Z

theorem SpatialStep.shift {v : D.Path} {m : ℕ} {H Z : ℝ}
    (hs : SpatialStep v S a h m x H Z) (b : ℝ) :
    SpatialStep (translated v b) S (a-b) h m x H Z := by
  obtain ⟨ζ,u,y,hu,hζ,hb,hw,he,hy⟩ := hs
  have hr := hu.shift (-b)
  have hz := hζ.shift (-b)
  have ht : a+h + -b = a-b+h := by ring
  rw [ht,← sub_eq_add_neg] at hr hz
  refine ⟨shiftField (-b) ζ,fun t => u (t- -b),y,?_,hz,?_,?_,?_,hy⟩
  · rw [translated,sub_add_cancel]
    exact hr
  · have e : shiftField (-b) ζ = fun z : SpaceTime 3 => ζ (z-(-b,0)) := by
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

theorem monotone_radius {R T : ℝ} {F : NavierStokes.Force 3} {u : ℝ → D.VGraph}
    {e : D.Path} (hc : SmoothControl D G K a h x σ R F u e)
    (hs : 0 < σ) (hr : R ≤ T) : SmoothControl D G K a h x σ T F u e := by
  refine ⟨hc.smooth,hc.support,fun j z => (hc.derivatives j z).trans
    (mul_le_mul_of_nonneg_left hr (mul_nonneg (coeff_nonneg _ _) (by positivity))),
    hc.load.trans hr,hc.solve,fun t ht => (hc.form t ht).trans hr,fun t ht =>
    (hc.last t ht).trans (mul_le_mul_of_nonneg_right hr hs.le)⟩

theorem smooth_window (G : Background 3) (hS : D.IsInteriorControl S) (s t : ℝ) :
    ∃ K : Set (Point 3), IsCompact K ∧ K ⊆ S ∧
    ∃ c J : ℝ, c ∈ Ioc 0 1 ∧ 1 ≤ J ∧
      ∀ {a h r : ℝ}, s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → ∀ x : D.VGraph, ‖x‖ ≤ r →
      ∀ σ : ℝ, σ ∈ Ioc 0 (c*h) →
      ∃ F v e, SmoothControl D G K a h x σ (Real.exp (J*(h⁻¹)^4)*r) F v e := by
  obtain ⟨K,hk,hi,c,J,hc,hj,H⟩ := smooth_interior G dim3 hS s t
  refine ⟨K,hk,hi,c,J,⟨hc.1,by linarith [hc.2]⟩,hj,?_⟩
  intro a h r ha hb hh x hx σ hs
  obtain ⟨F,v,e,hF⟩ := H a h ha hb hh x σ hs.1 hs.2
  refine ⟨F,v,e,monotone_radius hF hs.1 ?_⟩
  rw [inv_pow]
  exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le

set_option maxHeartbeats 1000000 in
theorem spatial_step {l u : Fin 3 → ℝ} {s t : ℝ} {v : D.Path}
    (hlr : ∀ i, l i < u i) (hQ : D.IsInteriorControl (region l u))
    (hav : Available D dim3 v G s t) (hcl : closure (region l u) ⊆ D.carrier)
    (hgap : ∀ {ι J : Type} [Fintype ι] [Fintype J] (M : Exterior D (region l u) ι)
      (T : D.TubeWidth) (l : J → ℕ), Function.Injective l → (∀ i, 0 < l i) → Three.StrongGap G M T l s t) (m : ℕ) :
    ∃ p C : ℝ, 0 < p ∧ 1 ≤ C ∧
      ∀ a h r : ℝ, s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → r ∈ Ioo 0 1 →
        gain C h r (1/8) ≤ 1 → ∀ x : D.VGraph, ‖x‖ ≤ r →
        SpatialStep v (region l u) a h m x (gain C h r (1/8)) (gain C h r (1+p)) := by
  obtain ⟨K,hK,hi,c,J,hc,hJ,H⟩ := smooth_window G hQ s t
  obtain ⟨T⟩ := D.tubeWidth_exists
  obtain ⟨ι,hι,M,d,hd,fields⟩ := spatial_data hlr hQ T hK hi hJ
  let j : Three.Mode → ℕ := fun i => (Fintype.equivFin Three.Mode i).val+1
  have hj : Function.Injective j := by
    intro i k he
    exact (Fintype.equivFin Three.Mode).injective (Fin.ext (Nat.add_right_cancel he))
  have hj' (i) : 0 < j i := Nat.succ_pos _
  let k := pulse3 m
  let n := k+2
  let q := Fintype.card (Index ι Three.Mode)
  obtain ⟨A,hA⟩ := bands M.n j
  obtain ⟨C,hC⟩ := M.fixed T n
  obtain ⟨Y,L,ε,hL,hε,Hend⟩ := endpoint hcl (hgap M T j hj hj') hj hj' k
  obtain ⟨N,U,hU,HF⟩ := fields n
  have hz := lt_min hd (lt_min hε (inv_pos.mpr (zero_lt_one.trans_le hA.large)))
  obtain ⟨X,hX,hb⟩ := spatial_budget Y D q m N hc hU J hL hz hA.large hC.large
  refine ⟨spatial.p (level3 m) N,X,spatial.p_pos _ _,hX,?_⟩
  intro a h r ha ht hh hr hsmall x hx
  let B := spatial.amp (level3 m) N c U h r
  let δ := spatial.delta (level3 m) r
  let σ := spatial.sigma (level3 m) N c h r
  obtain ⟨hδ,hle,hσ,hh',hB,h₉,h₂,hx₀,hctl,hsq,hend⟩ := hb h r hh hr hsmall
  obtain ⟨hd',hε',hA'⟩ := (show δ ≤ d ∧ δ ≤ ε ∧ δ ≤ A⁻¹ by simpa using hle)
  obtain ⟨F,y,e,hF⟩ := H ha ht hh x hx σ hσ
  have hfields := HF hh hr.1 hσ.1 (hσ.2.trans hh') ⟨hδ.1,hd'⟩ hF
  rw [← amp_size3 _ _ _ _ _ _ hr.1] at hfields
  obtain ⟨α,g,W,p,P,E,hw⟩ := hfields
  let f := columns hF.smooth
  have hm : m+2 ≤ n := Nat.add_le_add_right (pulse3_ge m) 2
  obtain ⟨hc₀,hb₀⟩ := hw.control hC hA hB hδ hm hh
  let ζ := M.control α δ j W P
  have hO := (singleForce_smooth 2 ζ).continuous
  let R := price D q m A C * B * δ⁻¹^Three.loss m
  have hR : ‖body D hO a (a+h)‖ ≤ R :=
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans hb₀
  have hbody := hR.trans (hctl.trans hsmall)
  have hab : a < a+h := lt_add_of_pos_right _ hh.1
  obtain ⟨V,w,dw,Q,hu,hv,hp,hg⟩ := hav ha hab ht hO (hx.trans hr.2.le) hbody
  have hx' : ‖x‖ ≤ R := by
    have h₁ : B ≤ R := (le_mul_of_one_le_left hB.1 (price_large hA.large hC.large)).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans (price_large hA.large hC.large))
        hB.1) (one_le_pow₀ ((one_le_inv₀ hδ.1).mpr hδ.2)))
    exact (hx.trans h₂).trans ((pow_le_of_le_one hB.1 hB.2 (by decide)).trans h₁)
  have hsm : SmoothControl D G K a h x σ (exp (J*(h⁻¹)^4)*r) (assemble f).uncurry y e := hF
  have hz' := Hend ha ht hh hB hδ hε' h₉ (hA.thin hδ hA') hC le_rfl
    (by unfold n k pulse3;omega) hw hsm (hx.trans h₂) hbody
    ((pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le hx' hR) 2).trans hsq) hp hg
  have hi' := hw.inside j
  refine ⟨ζ.val,V,w (a+h),hu,⟨ζ.regular,hi'.1,Set.Subset.trans hi'.2
    (prod_mono (Ioo_subset_Ioo_right (by linarith [hh.1])) (Subset.refl _))⟩,
    hc₀.mono hctl,?_,hv _ (right_mem_Icc.mpr hab.le),hz'.trans hend⟩
  intro q hq
  rw [hv q (Ioc_subset_Icc_self hq),add_sub_cancel_left]
  refine ⟨(w q).val.snd,(w q).property.1.1,?_⟩
  change ‖w q‖ < _
  have hs := hp.stable q (Ioc_subset_Icc_self hq)
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)] at hs
  refine (hs.trans (max_le ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans hx₀) (hb₀.trans hctl))).trans_lt ?_
  have h₅ : 0 < gain X h r (1/8) := by have := hr.1; unfold gain; positivity
  linarith only [h₅]

theorem spatial_rule {l u : Fin 3 → ℝ} {s t : ℝ} {v : D.Path}
    (hlr : ∀ i, l i < u i) (hQ : D.IsInteriorControl (region l u))
    (hav : Available D dim3 v G s t) (hcl : closure (region l u) ⊆ D.carrier)
    (hgap : ∀ {ι J : Type} [Fintype ι] [Fintype J] (M : Exterior D (region l u) ι)
      (T : D.TubeWidth) (l : J → ℕ), Function.Injective l → (∀ i, 0 < l i) → Three.StrongGap G M T l s t) :
    ∃ p C : ℕ → ℝ, (∀ m, 0 < p m) ∧
      GainRule (translated v s) (region l u) (t-s) p C (scalarEquation D (axis 2)) := by
  choose p C hp _ H using spatial_step hlr hQ hav hcl hgap
  refine ⟨p,C,hp,?_⟩
  intro a h m r x ha hh hu hb hr hr' hs hx
  have hz := H m (a+s) h r (by linarith) (by linarith) ⟨hh,hu⟩ ⟨hr,hr'⟩ hs x hx
  have ht := hz.shift s
  rw [add_sub_cancel_right] at ht
  obtain ⟨ζ,w,y,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht
  exact ⟨ζ,w,y,h₁,h₂,fun k hk z _ => h₃ z k hk,h₄,h₅,h₆⟩


end NavierStokes.Three
