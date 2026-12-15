module

public import NavierStokes.Remainder.SlowPrefix
public import NavierStokes.Control.VectorExtension

/-! # Smooth extension of the correction through the endpoints -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.ApproxSlow.Data

open Strong Remainder Pressure Linear

variable {d : ℕ} [NeZero d] {D : Domain d} {B ω₀ : Set (Point d)} {ε κ L t : ℝ}
    {w₀ w : Point d → Point d} {S : D.ApproxSlow B ω₀ ε κ L w₀ w}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity} {x : D.VGraph}
    (P : S.Data)
    {v : ℝ → D.VGraph} {r g : D.Path}

theorem extend (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hx : D.Represents x.val w₀) (hp : D.Prepared N x) (he : 0 < ε)
    (hv : Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (P.G.forward D)
      0 ε 0 P.forcing v r g) :
    ∃ a ∈ Ico (-1:ℝ) 0, ∃ b ∈ Ioc ε (ε+1), ∃ y u d' q,
      Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (P.G.forward D)
        a b y P.forcing u d' q ∧ EqOn u v (Icc 0 ε) := by
  obtain ⟨a,ha',y,u,r',g',hu,hu₀⟩ := P.prehistory ha hx hp he
  obtain ⟨b,hb,z,l,k,hz⟩ := next_evolution D.massInclusion_compact D.massInclusion_injective
    hn (P.G.forward_smooth D).continuous (P.forcing_mem ε (ε+1)) (v ε)
  have hj := hv.join hz he.le hb.1.le
  have hj' : Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (P.G.forward D)
      0 b (u 0) P.forcing (joinPath ε v z) (joinPath ε r l) (joinPath ε g k) := by
    rw [hu₀]
    exact hj
  refine ⟨a,ha',b,hb,_,_,_,_,hu.join hj' ha'.2.le (he.le.trans hb.1.le),?_⟩
  intro t ht
  exact (joinPath_right_eq hj'.initial.symm ht.1).trans (joinPath_left ht.2)

omit [NeZero d] in
theorem mid (ht : t ∈ Icc 0 ε) : t ∈ Icc (-1) (ε+1) :=
  ⟨(neg_nonpos.mpr zero_le_one).trans ht.1,ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem classical (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hx : D.Represents x.val w₀) (hp : D.Prepared N x) (he : 0 < ε)
    (hv : Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (P.G.forward D)
      0 ε 0 P.forcing v r g) :
    ∃ W : ℝ → Point d → Point d, ∃ q : ℝ → Point d → ℝ,
      ContDiff ℝ ∞ (Function.uncurry W) ∧ ContDiff ℝ ∞ (Function.uncurry q) ∧
      ∀ t ∈ Icc 0 ε, D.Represents (v t).val (W t) ∧ EqOn (W t) 0 (frontier D.carrier) ∧
      ∀ z ∈ D.carrier, D.pointNS W q t z + fderiv ℝ (W t) z (S.U t z) +
        fderiv ℝ (S.U t) z (W t z) = P.F (t,z) := by
  obtain ⟨a,ha',b,hb,y,u,d',k,hu,heq⟩ := P.extend hn ha hx hp he hv
  obtain ⟨l,hl⟩ := hu.smooth_load (hF := P.smooth) hn ha (fun t ht =>
    P.solenoidal ⟨ha'.1.trans ht.1.le,ht.2.le.trans hb.2⟩)
  obtain ⟨ho,hl'⟩ := hl.orders (hF := P.smooth) hd
  let V := Function.curry (Strong.field (D.massInclusion ∘ u))
  let p := Function.curry (pressureField D l)
  obtain ⟨W,q,hW,hq,_,_,hE⟩ := extend_pair (D := D) (U := V) (p := p)
    (field_smooth isOpen_Ioo ho) (pressureField_smooth isOpen_Ioo hl') ha'.2 hb.1
  refine ⟨W,q,hW,hq,fun t ht => ?_⟩
  have ht' : t ∈ Ioo a b := ⟨ha'.2.trans_le ht.1,ht.2.trans_lt hb.1⟩
  have hV := (hE t ht).1
  refine ⟨represents_of_velocity (hW.comp (contDiff_const.prodMk contDiff_id)) ?_,?_,?_⟩
  · rw [← heq ht]
    exact (field_ae ho ht').symm.trans
      ((ae_restrict_mem D.isOpen.measurableSet).mono fun _ hm => hV (subset_closure hm))
  · intro z hz
    rw [← hV (frontier_subset_closure hz)]
    exact field_boundary_zero ho ht' (D.VEmbed_mem (u t)) hz
  · intro z hz
    have h := hl.pointwise (hF := P.smooth) ho hl' ht' hz
    change D.pointNS V p t z + fderiv ℝ (V t) z (P.G.slice t z) +
      fderiv ℝ (P.G.slice t) z (V t z) = P.F (t,z) at h
    have h₁ : V t =ᶠ[𝓝 z] W t :=
      mem_of_superset (D.isOpen.mem_nhds hz) fun _ hm => hV (subset_closure hm)
    have h₂ : P.G.slice t =ᶠ[𝓝 z] S.U t :=
      mem_of_superset (D.isOpen.mem_nhds hz) fun _ hm => (P.background t (mid ht)).symm (subset_closure hm)
    rw [((hE t ht).2.2 z hz).1,h₁.fderiv_eq,h₂.fderiv_eq,h₁.eq_of_nhds,h₂.eq_of_nhds] at h
    exact h

end NavierStokes.Domain.ApproxSlow.Data
