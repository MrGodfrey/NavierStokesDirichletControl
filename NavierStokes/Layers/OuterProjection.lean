module

public import NavierStokes.Layers.OuterAmbient

/-! # Space-time Helmholtz decomposition with compact time support -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B Q : Set (Point d)} {ε κ t : ℝ}

theorem active_of_zero {E G : Type*} [Zero E] [Zero G] {F : ℝ → E} {H : ℝ → G}
    (hF : tsupport F ⊆ Ioo 0 ε) (h : ∀ t, F t = 0 → H t = 0) :
    tsupport H ⊆ Ioo 0 ε := by
  intro t ht
  by_contra hn
  have hz := notMem_tsupport_iff_eventuallyEq.mp
    (show t ∉ tsupport F from fun h => hn (hF h))
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
  exact hz.mono h

theorem active_of_both {E G H : Type*} [Zero E] [Zero G] [Zero H]
    {F : ℝ → E} {A : ℝ → G} {P : ℝ → H} (hF : tsupport F ⊆ Ioo 0 ε)
    (hA : tsupport A ⊆ Ioo 0 ε) (h : ∀ t, F t = 0 → A t = 0 → P t = 0) :
    tsupport P ⊆ Ioo 0 ε := by
  intro t ht
  by_contra hn
  have hz := notMem_tsupport_iff_eventuallyEq.mp
    (show t ∉ tsupport F from fun h => hn (hF h))
  have ha := notMem_tsupport_iff_eventuallyEq.mp
    (show t ∉ tsupport A from fun h => hn (hA h))
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
  exact (hz.and ha).mono fun _ he => h _ he.1 he.2

theorem outer_gradient_smooth {u : ℝ → Point d → ℝ} (hu : ContDiff ℝ ∞ u.uncurry) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => gradient (u t))) := by
  have hc : ContDiff ℝ ∞ (Function.uncurry (fun w : ℝ × Point d => u w.1)) :=
    hu.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp
    (hc.fderiv contDiff_snd (by simp))

structure OuterProjection (D : Domain d) (ε : ℝ) (F : Flow d) where
  V : Flow d
  q : ℝ → Point d → ℝ
  field : ContDiff ℝ ∞ V.uncurry
  pressure : ContDiff ℝ ∞ q.uncurry
  support : tsupport V ⊆ Ioo 0 ε
  scalar_support : tsupport q ⊆ Ioo 0 ε
  sol : ∀ t, D.SmoothSolenoidal (V t)
  tangent : ∀ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,V t x⟫ = 0
  split : ∀ t x, F t x = V t x + gradient (q t) x

theorem outerProjection [NeZero d] (T : D.TubeWidth) {F : Flow d}
    (hF : ContDiff ℝ ∞ F.uncurry) (hI : tsupport F ⊆ Ioo 0 ε) :
    Nonempty (D.OuterProjection ε F) := by
  let a := fun t x => ⟪D.normalExtension x,F t x⟫
  have ha : D.ScalarFamily a :=
    ((D.normalExtension_smooth.comp contDiff_snd).inner ℝ hF).contDiffOn
  let p := fun t => T.seed (a t)
  have hp : ContDiff ℝ ∞ p.uncurry := T.seedWeight.pull_family ha
  let G := fun t => F t - gradient (p t)
  have hG : ContDiff ℝ ∞ G.uncurry := hF.sub (outer_gradient_smooth hp)
  have hN (t) (x) (hx : x ∈ frontier D.carrier) : ⟪D.normal x,G t x⟫ = 0 := by
    dsimp only [G,p,Pi.sub_apply]
    rw [inner_sub_right,T.seed_normal (ha.spatial t) hx]
    simp [a,D.normalExtension_eq hx]
  have hV (t) : D.SmoothSolenoidal (D.lerayVelocity (G t)) := by
    apply D.leray_zero_flux (flow_slice hG t)
    exact (integral_congr_ae (D.ae_boundary.mono (hN t))).trans (integral_zero _ _)
  let r := fun t => p t + D.lerayPressure (G t)
  have hr : D.ScalarFamily r := hp.contDiffOn.add (D.lerayPressure_joint (G := G) hG.contDiffOn).smooth
  have hs : tsupport r ⊆ Ioo 0 ε := by
    apply active_of_zero hI
    intro t ht
    have hp₀ : p t = 0 := by funext x; simp [p,seed,Weight.pull,a,ht]
    have hg₀ : G t = 0 := by funext x; simp [G,hp₀,ht,gradient]
    dsimp only [r]
    rw [hp₀,hg₀,zero_add]
    exact D.lerayPressure_zero contDiffOn_const (by simp)
  obtain ⟨q,hq,hqI,he⟩ := extend_active hr.smooth hs
  let V := fun t => F t - gradient (q t)
  have hv : ContDiff ℝ ∞ V.uncurry := hF.sub (outer_gradient_smooth hq)
  have hm (t) : EqOn (V t) (D.lerayVelocity (G t)) (closure D.carrier) := by
    intro x hx
    have hd := D.uniqueDiffOn_closure x hx
    have hp' := (flow_slice hp t).differentiable (by simp) x
    have hq' := (flow_slice hq t).differentiable (by simp) x
    have hl := (D.lerayPressure_joint (G := G) hG.contDiffOn).spatial t
    rw [D.lerayVelocity_eq _ hx]
    change F t x - gradient (q t) x =
      F t x - gradient (p t) x - gradientWithin (D.lerayPressure (G t)) (closure D.carrier) x
    rw [gradient,← fderivWithin_eq_fderiv hd hq',← fderivWithin_congr' (he t) hx]
    unfold r
    rw [fderivWithin_add hd hp'.differentiableWithinAt (hl.differentiableOn (by simp) _ hx),
      fderivWithin_eq_fderiv hd hp',map_add,sub_add_eq_sub_sub]
    rfl
  refine ⟨⟨V,q,hv,hq,active_of_both hI hqI ?_,hqI,?_,?_,fun _ _ => (sub_add_cancel _ _).symm⟩⟩
  · intro t ht hq'
    funext x
    simp [V,ht,hq',gradient]
  · intro t
    refine ⟨(flow_slice hv t).contDiffOn,?_⟩
    intro x hx
    have heq := (hm t).eventuallyEq_of_mem (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)
    rw [← Piola.div_coords ((flow_slice hv t).differentiable (by simp) x),Piola.div,
      heq.fderiv_eq,← Piola.div,Piola.div_coords (closure_diff_at (hV t).smooth hx)]
    exact (hV t).div x hx
  · intro t x hx
    rw [hm t (frontier_subset_closure hx),D.lerayVelocity_eq _ (frontier_subset_closure hx),
      inner_sub_right,hN t x hx,real_inner_comm,inner_gradientWithin_left,
      D.lerayPressure_normal (flow_slice hG t).contDiffOn hx,sub_zero]

end NavierStokes.Domain
