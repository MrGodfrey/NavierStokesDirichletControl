module

public import NavierStokes.BoundaryDirection.MixedMomentum
public import NavierStokes.Remainder.Evolution
public import NavierStokes.Strong.Convection
import Mathlib.Tactic.Abel

/-! Recovery of the homogeneous strong equation after the boundary data vanish. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}

open Remainder Energy
variable {z : ℝ → D.gradientGraph (Point d)} {p : ℝ → D.Bulk ℝ} {s t : ℝ}
  {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

omit [NeZero d] in
theorem StrongState.integral (h : StrongState D a b z e R) (ha : a ≤ s)
    (hst : s ≤ t) (hb : t ≤ b) :
    D.H1Embed (z t) = D.H1Embed (z s) + ∫ r in Ioc s t, e r := by
  refine ext_inner_left ℝ fun v => ?_
  let L := innerSL ℝ v
  have hu : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hst,uIcc_of_le (ha.trans (hst.trans hb))]
    exact Icc_subset_Icc ha hb
  have he := (L.lipschitzWith.comp_absolutelyContinuousOnInterval
    (h.ac.mono hu)).integral_deriv_eq_sub
  have hm := timeMeasure_Ioc_le ha hb
  have hd : ∀ᵐ r ∂volume.restrict (Ioc s t),
      deriv (L ∘ (D.H1Embed ∘ z)) r = ⟪v,e r⟫ := by
    filter_upwards [ae_mono hm h.derivative] with r hr
    exact (L.hasFDerivAt.comp_hasDerivAt r hr).deriv
  rw [intervalIntegral.integral_of_le hst,integral_congr_ae hd,
    integral_inner ((h.rate.mem.mono_measure hm).integrable (by norm_num))] at he
  rw [inner_add_right,he]
  exact (add_sub_cancel (L (D.H1Embed (z s))) (L (D.H1Embed (z t)))).symm

set_option maxHeartbeats 600000 in
private theorem tail_elliptic {v : D.VGraph} {e c : D.Velocity} {q : D.Bulk ℝ}
    (hm : MomentumAt D G t v.val e q (-c)) :
    ContinuousLinearMap.adjoint D.massInclusion (G.forward D t v-c-e) = v := by
  apply ext_inner_left ℝ
  intro x
  have h := hm (D.vToDirichlet x)
  have hx : D.traceDerivs (D.vToDirichlet x).val.snd = 0 :=
    congrArg Subtype.val ((D.divergence_eq_zero_iff (D.vToDirichlet x)).mpr x.property)
  rw [hx,inner_zero_right,sub_zero] at h
  change ⟪v.val.snd,x.val.snd⟫ = ⟪-c - transport D G t v.val - e,x.val.fst⟫ at h
  rw [ContinuousLinearMap.adjoint_inner_right,forward_eq,D.VGraph_inner]
  change ⟪x.val.fst,v.val.fst-transport D G t v.val-c-e⟫ = _
  rw [real_inner_comm x.val.snd,real_inner_comm x.val.fst] at h
  rw [h]
  simp only [inner_sub_right,inner_neg_right,D.VEmbed_apply]
  abel

private theorem tail_point {v : D.VGraph} {U : D.vectorSobolev 2}
    {p : D.Bulk ℝ} {c r : D.Velocity} (hd : d=2 ∨ d=3)
    (hv : D.vectorSobolevEmbed 2 U = D.H1Embed (D.toH1Graph v))
    (hc : SelfAt D (D.toH1Graph v) c)
    (hp : MomentumAt D G t v.val r p (-c)) (hn : Advects D N) :
    let C := selfLoad D hd U v
    let g := G.forward D t v-C-r
    ContinuousLinearMap.adjoint D.massInclusion g = v ∧
      r + g = (0:D.Path) t + G.forward D t v - N v g := by
  intro C g
  have hC : SelfAt D (D.toH1Graph v) C := by
    have hh := Entry.advect_ae D hd U (D.toH1Graph v)
    rw [hv] at hh
    exact hh
  have heq : c = C := by
    apply Lp.ext
    filter_upwards [hc,hC] with x hx hy using hx.trans hy.symm
  rw [heq] at hp
  have he : ContinuousLinearMap.adjoint D.massInclusion g = v :=
    tail_elliptic (v := v) (c := C) hp
  refine ⟨he,?_⟩
  have hN := hn v g
  have heq : D.VAdjoint g = v := he
  rw [heq] at hN
  have hn' : N v g = C := by
    apply Lp.ext
    filter_upwards [hN,hC] with x hx hy using hx.trans hy.symm
  rw [hn',Pi.zero_apply,zero_add]
  exact add_sub_cancel _ _

omit [NeZero d] in
private theorem tail_continuous (hz : StrongState D a b z e R) (ha : a ≤ s)
    (hw : ∀ t ∈ Icc s b, D.toH1Graph (w t) = z t) : ContinuousOn w (Icc s b) := by
  refine Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr ?_
  have hc : ContinuousOn (fun t => (z t).val) (Icc s b) :=
    continuous_subtype_val.comp_continuousOn (hz.continuous.mono (Icc_subset_Icc ha le_rfl))
  exact hc.congr (fun t ht => congrArg Subtype.val (hw t ht))

omit [NeZero d] in
private theorem tail_mem (hz : StrongState D a b z e R) (ha : a ≤ s)
    (hw : ∀ t ∈ Icc s b, D.toH1Graph (w t) = z t) (hU : TimeBound a b W R)
    (hd : d=2 ∨ d=3) (G : Background d) :
    MemLp (fun t => G.forward D t (w t)-selfLoad D hd (W t) (w t)-e t) 2
      (timeMeasure s b) := by
  have hc := tail_continuous hz ha hw
  have ht := timeMeasure_mono ha (le_refl b)
  have hs := Icc_subset_Icc ha (le_refl b)
  have hv (t) (ht : t ∈ Icc s b) : ‖w t‖ ≤ R := by
    change ‖D.toH1Graph (w t)‖ ≤ R
    rw [hw t ht]
    exact hz.h1 t (hs ht)
  have hm := mixed_product (D := D) (selfLoad D hd) (hU.restrict ha (le_refl b)) hc
    hz.rate.nonneg hv
  have hl : MemLp (fun t => G.forward D t (w t)) 2 (timeMeasure s b) := by
    have h := rhs_mem (B := G.forward D) (f := 0) (G.forward_smooth D).continuous.continuousOn
      MemLp.zero hc
    unfold rhs at h
    simpa only [Pi.zero_apply,zero_add] using h
  have hx := (hl.sub hm.mem).sub (hz.rate.mem.mono_measure ht)
  simp only [Pi.sub_def] at hx
  exact hx

set_option maxHeartbeats 500000 in
private theorem tail_recover (h : Nonlinear D G a b z e p)
    (hz : StrongState D a b z e R) (ha : a ≤ s) (hb : s ≤ b)
    (w : ℝ → D.VGraph) (hw : ∀ t ∈ Icc s b, D.toH1Graph (w t) = z t)
    (hd : d=2 ∨ d=3) (hn : Advects D N) :
    ∃ g : D.Path, Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (G.forward D)
      s b (w s) 0 w e g := by
  have he (t) (ht : t ∈ Icc s b) : D.massInclusion (w t) = D.H1Embed (z t) :=
    congrArg D.H1Embed (hw _ ht)
  have hc := tail_continuous hz ha hw
  have ht := timeMeasure_mono ha (le_refl b)
  obtain ⟨U,hU,hU'⟩ := hz.h2
  let B := G.forward D
  let C : D.Path := fun t => selfLoad D hd (U t) (w t)
  let g : D.Path := fun t => B t (w t)-C t-e t
  have ha' : ∀ᵐ t ∂timeMeasure s b, ContinuousLinearMap.adjoint D.massInclusion (g t) = w t ∧
      e t + g t = (0:D.Path) t + G.forward D t (w t) - N (w t) (g t) := by
    filter_upwards [ae_mono ht h.equation,ae_mono ht hU',ae_restrict_mem measurableSet_Ioo]
      with t hq he' hmem
    obtain ⟨c,hc',hp⟩ := hq
    have hw' := hw t (Ioo_subset_Icc_self hmem)
    rw [← hw'] at hc' hp he'
    exact tail_point (D := D) (v := w t) (t := t) (G := G) (U := U t) (r := e t) (p := p t) (c := c) hd he' hc' hp hn
  have hg : MemLp g 2 (timeMeasure s b) := tail_mem hz ha hw hU hd G
  refine ⟨g,rfl,hc,hz.rate.mem.mono_measure ht,hg,fun t hmem => ?_,
    ha'.mono (fun _ h => h.1),ha'.mono (fun _ h => h.2)⟩
  rw [he t hmem,he s (left_mem_Icc.mpr hb),hz.integral ha hmem.1 hmem.2]

theorem Nonlinear.tail (h : Nonlinear D G a b z e p)
    (hz : StrongState D a b z e R) (ha : a ≤ s) (hb : s ≤ b)
    (hv : ∀ t ∈ Icc s b, D.H1Embed (z t) ∈ D.V)
    (hd : d=2 ∨ d=3) (hn : Advects D N) :
    ∃ (w : ℝ → D.VGraph) (g : D.Path),
      Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (G.forward D) s b (w s) 0 w e g ∧
      ∀ t ∈ Icc s b, D.toH1Graph (w t) = z t := by
  classical
  let w : ℝ → D.VGraph := fun t => if ht : t ∈ Icc s b then
    ⟨(z t).val,(D.mem_VGraph_iff (z t).val).mpr ⟨hv t ht,(z t).property⟩⟩ else 0
  have hw (t) (ht : t ∈ Icc s b) : D.toH1Graph (w t) = z t := by
    unfold w
    rw [dite_eq_left ht]
    rfl
  obtain ⟨g,hg⟩ := tail_recover h hz ha hb w hw hd hn
  exact ⟨w,g,hg,hw⟩

end NavierStokes.Linear.Boundary
