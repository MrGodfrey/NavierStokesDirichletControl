module

public import NavierStokes.Layers.SmallSupported
public import NavierStokes.Control.VectorExtension

/-! # Extending the active modes and slow trajectory into ambient space -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B Q : Set (Point d)} {ε κ t : ℝ}

theorem extend_active {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → Point d → E}
    (hF : ContDiffOn ℝ ∞ F.uncurry (univ ×ˢ closure D.carrier))
    (hI : tsupport F ⊆ Ioo 0 ε) :
    ∃ G : ℝ → Point d → E, ContDiff ℝ ∞ G.uncurry ∧ tsupport G ⊆ Ioo 0 ε ∧
      ∀ t, EqOn (F t) (G t) (closure D.carrier) := by
  obtain ⟨g,hg,_,he⟩ := D.extend_cylinder (a := 0) (b := ε)
    (hF.mono (prod_mono (subset_univ _) (Subset.refl _)))
  have hK := isCompact_Icc.of_isClosed_subset (isClosed_tsupport F)
    (hI.trans Ioo_subset_Icc_self)
  obtain ⟨χ,_,hχ,_,hs,_,_,hw,h1⟩ := smooth_plateau hK isOpen_Ioo hI
  have hχ' : ContDiff ℝ ∞ (fun p : ℝ × Point d => χ p.1) := hχ.comp contDiff_fst
  refine ⟨χ • Function.curry g,hχ'.smul hg,(tsupport_smul_subset_left _ _).trans hs,?_⟩
  intro t x hx
  change F t x = χ t • g (t,x)
  by_cases ht : t ∈ tsupport χ
  · have ha : F t x = g (t,x) := @he (t,x) ⟨Ioo_subset_Icc_self (hs ht),hx⟩
    rw [← ha]
    by_cases hk : t ∈ tsupport F
    · rw [h1 _ (hw hk),one_smul]
    rw [image_eq_zero_of_notMem_tsupport hk,Pi.zero_apply,smul_zero]
  rw [image_eq_zero_of_notMem_tsupport ht,zero_smul]
  have hn : t ∉ tsupport F := fun hk => ht (subset_tsupport χ
    (by change χ t ≠ 0; rw [h1 _ (hw hk)]; exact one_ne_zero))
  rw [image_eq_zero_of_notMem_tsupport hn,Pi.zero_apply]

/-- Globally smooth representatives of the slow solution. -/
structure SlowFlow.Ambient (S : D.SlowFlow B Q ε κ) where
  U : Flow d
  p : ℝ → Point d → ℝ
  field : ContDiff ℝ ∞ U.uncurry
  pressure : ContDiff ℝ ∞ p.uncurry
  eq : ∀ t ∈ Icc 0 ε, EqOn (S.U t) (U t) (closure D.carrier)
  sol : ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier, Piola.div (U t) x = 0
  ns : ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier, D.pointNS U p t x = S.f (t,x)

theorem SlowFlow.ambient (S : D.SlowFlow B Q ε κ) : Nonempty S.Ambient := by
  have h : Icc (-1:ℝ) (ε+1) ×ˢ closure D.carrier ⊆ univ ×ˢ closure D.carrier :=
    prod_mono (subset_univ _) (Subset.refl _)
  obtain ⟨A,hA,_,ha⟩ := D.extend_cylinder (S.smooth.mono h)
  obtain ⟨p,hp,_,hb⟩ := D.extend_cylinder (S.pressure.smooth.mono h)
  have hi {t} (ht : t ∈ Icc 0 ε) : t ∈ Ioo (-1) (ε+1) :=
    ⟨neg_one_lt_zero.trans_le ht.1,ht.2.trans_lt (lt_add_one ε)⟩
  have he (t) (ht : t ∈ Icc (-1) (ε+1)) : EqOn (S.U t) (Function.curry A t)
      (closure D.carrier) := fun x hx => @ha (t,x) ⟨ht,hx⟩
  have hm (t) (ht : t ∈ Icc 0 ε) (x) (hx : x ∈ D.carrier) :=
    pointNS_congr_cylinder (p := S.p) (q := Function.curry p) he
      (fun r hr y hy => @hb (r,y) ⟨hr,hy⟩) (hi ht) hx
  refine ⟨⟨Function.curry A,Function.curry p,hA,hp,
    fun t ht => he t (Ioo_subset_Icc_self (hi ht)),?_,fun t ht x hx =>
      (hm t ht x hx).1.symm.trans (S.equation t ht x hx)⟩⟩
  intro t ht x hx
  rw [← (hm t ht x hx).2,Piola.div_coords (closure_diff_at (S.solenoidal t ht).smooth hx)]
  exact (S.solenoidal t ht).div x hx

structure WallMode.Ambient (W : D.WallMode B (Ioo 0 ε)) where
  U : Flow d
  p : ℝ → Point d → ℝ
  field : ContDiff ℝ ∞ U.uncurry
  pressure : ContDiff ℝ ∞ p.uncurry
  support : tsupport U ⊆ Ioo 0 ε
  scalar_support : tsupport p ⊆ Ioo 0 ε
  eq : ∀ t, EqOn (W.U t) (U t) (closure D.carrier)
  sol : ∀ t, ∀ x ∈ D.carrier, Piola.div (U t) x = 0
  grad : ∀ t, EqOn (gradient (p t)) (U t) (D.carrier \ B)

theorem WallMode.ambient (W : D.WallMode B (Ioo 0 ε)) : Nonempty W.Ambient := by
  obtain ⟨U,hU,hs,he⟩ := extend_active (D := D) W.generated.smooth W.support
  obtain ⟨p,hp,ht,hg⟩ := extend_active (D := D) W.potential.smooth W.scalar_support
  refine ⟨⟨U,p,hU,hp,hs,ht,he,?_,?_⟩⟩
  · intro t x hx
    have h := (he t).eventuallyEq_of_mem (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)
    have hm := W.generated.spatial t
    rw [Piola.div,← h.fderiv_eq,← Piola.div,Piola.div_coords (closure_diff_at hm.smooth hx)]
    exact hm.div x hx
  · intro t x hx
    rw [← he t (subset_closure hx.1),W.potential.gradient t ⟨subset_closure hx.1,hx.2⟩,
      gradientWithin,fderivWithin_congr' (hg t) (subset_closure hx.1),
      fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx.1) subset_closure)]
    rfl

end NavierStokes.Domain
