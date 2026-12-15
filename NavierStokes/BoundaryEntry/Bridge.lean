module

public import NavierStokes.BoundaryEntry.Reference
public import NavierStokes.BoundaryEntry.Segments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Shooting in the enlarged domain and choosing the two transition lengths

The terminal transition is fixed before the shooting accuracy. The initial
one is selected only after the entire controlled path has been fixed. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain Pressure Remainder Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {Γ : Set (Point d)}
    {a b c s t l m η τ : ℝ} {P Q Z : Pair d} {u v : ℝ → D.VGraph}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    (E : D.Enlargement Γ)
    {H : E.G.VGraph →L[ℝ] E.G.Velocity →L[ℝ] E.G.Velocity}

def outer (E : D.Enlargement Γ) := E.G.carrier \ closure D.carrier

theorem arc_models (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := E.G.VGraph) (H := E.G.Velocity) E.G.massInclusion H)
    (ha : Advects E.G H) {x : E.G.VGraph}
    (A : E.G.VectorArc H (outer E) a τ b x) (hs : a < s) (hl : l < A.stop) :
    ∃ Z : Pair d, ∀ t ∈ Icc s l, Z.Models D (E.restrict ∘ E.G.VEmbed ∘ A.w) t ∧
      ∀ x ∈ frontier D.carrier, x ∉ E.patch → Z.U t x = 0 := by
  obtain ⟨U,p,hU,hp,he⟩ := A.classical_to hd hn ha hs hl
  refine ⟨⟨U,p,hU,hp⟩,fun t ht => ?_⟩
  obtain ⟨hv,hw,h⟩ := he t ht
  refine ⟨⟨fun x hx => ⟨(h _ (E.sub hx)).1,?_⟩,
    (E.restrict_ae _).trans (hv.filter_mono (ae_mono E.bulk_le))⟩,
    fun x hx hm => hw x (E.common_wall hx hm)⟩
  have hf : A.F (t,x) = 0 := image_eq_zero_of_notMem_tsupport fun ht =>
    (A.support ht).2.2 (subset_closure hx)
  change D.pointNS U p t x = 0
  have h' := (h _ (E.sub hx)).2
  rw [hf,pointNS,E.G.vectorLaplace_eq _ (E.sub hx)] at h'
  rw [pointNS,D.vectorLaplace_eq _ hx]
  exact h'

private theorem choose_time (hab : a < b) {p : ℝ → Prop} (hp : ∀ᶠ s in 𝓝 a, p s) :
    ∃ s ∈ Ioo a b, s-a ≤ 1 ∧ p s := by
  have hm := (hp.and ((gt_mem_nhds hab).and (gt_mem_nhds
    (show a < a+1 by linarith)))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi a))
  obtain ⟨s,⟨hs,hb,hc⟩,ha⟩ := (hm.and self_mem_nhdsWithin).exists
  exact ⟨s,⟨ha,hb⟩,by linarith,hs⟩

set_option maxHeartbeats 850000 in
theorem bridge (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (hn' : Relative (V := E.G.VGraph) (H := E.G.Velocity) E.G.massInclusion H)
    (ha' : Advects E.G H) (hdri : E.G.ShortDrive H (outer E))
    (hp : Reference D a m u P) (hq : Reference D b c v Q)
    (hm : m < b) (ht : t ∈ Ioo b c) (hη : 0 < η) :
    ∃ s ∈ Ioo a m, ∃ l ∈ Ioo b t, ∃ Z : Pair d,
      (∀ y ∈ Icc (a+(s-a)/4) l, ∀ x ∈ frontier D.carrier, x ∉ E.patch → Z.U y x = 0) ∧
      ∃ r δ : ℝ, 0 < r ∧ Segment D N a b r δ (splice Z P a s) ∧
        Segment D N b c δ η (splice Q Z b l) := by
  obtain ⟨K,hK,hks⟩ := hq.regular
  let Y := E.extendV (v b)
  obtain ⟨δ,hδ,finish⟩ := segments hd hn b c K K (‖Y‖+1) hη
  obtain ⟨T,hT,shoot⟩ := vector_tail_track hdri hn' Y hδ
  obtain ⟨l,hl,hlen,hl',hlT⟩ := choose_time ht.1
    ((hks δ hδ).and (gt_mem_nhds (show b < b+T by linarith)))
  have hlt := hl.2.trans ht.2
  obtain ⟨A,hstop,hgap,htail⟩ := shoot hp.ordered hm hl.1 hlT.le
    (show 0 < Real.sqrt (l-b)*δ from mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hl.1)) hδ)
      (E.extendV (u a))
  let w : D.Path := E.restrict ∘ E.G.VEmbed ∘ A.w
  have hnear : ‖w b - D.VEmbed (v b)‖ ≤ Real.sqrt (l-b)*δ := by
    have he := (E.restrict_norm _).trans hgap.le
    rw [map_sub,show E.G.massInclusion Y = E.extend (D.VEmbed (v b)) from rfl,
      E.restrict_extend] at he
    exact he
  obtain ⟨L,hL,hls⟩ := hp.regular
  obtain ⟨J,hJ,hjs⟩ := tracks A.solution (hp.ordered.le.trans hm.le)
  obtain ⟨r,hr,start⟩ := segments hd hn a b J J L hδ
  obtain ⟨s,hs,hslen,hs',hs''⟩ := choose_time hp.ordered ((hls r hr).and (hjs r hr))
  have hsb := hs.2.trans hm
  obtain ⟨Z,hZ⟩ := arc_models E hd hn' ha' A (show a < a+(s-a)/4 by linarith [hs.1]) hstop
  have h₁ : Link D a s b w (D.VEmbed ∘ u) Z P :=
    ⟨hs.1,hsb.le,hslen,fun y hy => (hZ y ⟨hy.1,hy.2.trans hl.1.le⟩).1,
      fun y hy => hp.models y ⟨hy.1,hy.2.trans hs.2.le⟩⟩
  have h₂ : Link D b l c (D.VEmbed ∘ v) w Q Z :=
    ⟨hl.1,hlt.le,hlen,fun y hy => hq.models _ ⟨by linarith [hy.1,hl.1],hy.2⟩,
      fun y hy => (hZ y ⟨by linarith [hs.1,hy.1],hy.2⟩).1⟩
  have he : w a = D.VEmbed (u a) := by
    change E.restrict (E.G.VEmbed (A.w a)) = _
    rw [A.strong.initial]
    exact E.restrict_extend _
  refine ⟨s,hs,l,hl,Z,fun y hy => (hZ y hy).2,r,δ,hr,
    start h₁ (hJ.restrict E) ((hs'' ⟨hs.1.le,hsb.le⟩).restrict E)
      (hs' (Ioo_subset_Icc_self hs)) ?_,
    finish h₂ hK (hl' ⟨hl.1.le,hlt.le⟩) (htail.restrict E) hnear⟩
  rw [Function.comp_apply,he,sub_self,norm_zero]
  positivity

end NavierStokes.Linear.Boundary.Entry
