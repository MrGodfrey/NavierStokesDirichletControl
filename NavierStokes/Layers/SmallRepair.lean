module

public import NavierStokes.Layers.SmallHarmonic

/-! # Ambient smooth realization of the harmonic repair for one amplitude -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} [NeZero d] {D : Domain d} {A : Flow d} {a b : ℝ}

structure Potential (D : Domain d) (I : Set ℝ) where
  R : Flow d
  P : ℝ → Point d → ℝ
  field : ContDiff ℝ ∞ R.uncurry
  pressure : ContDiff ℝ ∞ P.uncurry
  grad : ∀ t ∈ I, EqOn (gradient (P t)) (R t) D.carrier
  sol : ∀ t ∈ I, ∀ x ∈ D.carrier, Piola.div (R t) x = 0

variable (T : D.TubeWidth)

theorem repair_zero {x : Point d} (hx : x ∈ closure D.carrier) : T.repair 0 x = 0 := by
  have h : gradient (T.seed 0) = 0 := by
    have he : T.seed 0 = fun _ => 0 := by funext y; simp [seed,Weight.pull]
    funext y
    simp [he,gradient]
  rw [repair,h]
  exact D.lerayVelocity_id (F := 0) contDiffOn_const (by simp) hx

theorem potential_exists {q : ℝ → Point d → ℝ} (hq : D.ScalarFamily q)
    (hz : ∀ t, (∫ x, q t x ∂D.surface) = 0) (a b : ℝ) :
    ∃ H : Potential D (Icc a b), ∀ t ∈ Icc a b,
      EqOn (H.R t) (T.repair (q t)) (closure D.carrier) := by
  let u := fun t => T.seed (q t)
  let v := fun t => gradient (u t)
  have hu : ContDiff ℝ ∞ u.uncurry := T.seedWeight.pull_family hq
  have hv : ContDiff ℝ ∞ v.uncurry := by
    have hc : ContDiff ℝ ∞ (Function.uncurry (fun w : ℝ × Point d => u w.1)) :=
      hu.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp
      (hc.fderiv contDiff_snd (by simp))
  have hp := D.lerayPressure_joint (G := v) hv.contDiffOn
  have hI : Icc a b ×ˢ closure D.carrier ⊆ (univ : Set ℝ) ×ˢ closure D.carrier :=
    prod_mono (subset_univ _) (Subset.refl _)
  obtain ⟨p,hp',_,he⟩ := D.extend_cylinder (hp.smooth.mono hI)
  obtain ⟨r,hr,_,hd⟩ := D.extend_cylinder ((T.repair_family hq).mono hI)
  let R : Flow d := Function.curry r
  let P := fun t => u t - Function.curry p t
  have hs : ContDiff ℝ ∞ P.uncurry := hu.sub hp'
  have hR : ContDiff ℝ ∞ R.uncurry := hr
  have hl (t) (ht : t ∈ Icc a b) : EqOn (R t) (T.repair (q t)) (closure D.carrier) :=
    fun x hx => (hd (show (t,x) ∈ _ from ⟨ht,hx⟩)).symm
  refine ⟨⟨R,P,hR,hs,?_,?_⟩,hl⟩
  · intro t ht x hx
    have hm := D.isOpen.mem_nhds hx
    have hk : Function.curry p t =ᶠ[𝓝 x] D.lerayPressure (v t) :=
      (D.isOpen.eventually_mem hx).mono fun y hy =>
        (he (show (t,y) ∈ _ from ⟨ht,subset_closure hy⟩)).symm
    have h₁ : ContDiff ℝ ∞ (u t) := hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have h₂ : ContDiff ℝ ∞ (Function.curry p t) := hp'.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    rw [hl t ht (subset_closure hx),repair,D.lerayVelocity_eq _ (subset_closure hx)]
    change gradient (u t - Function.curry p t) x =
      gradient (u t) x - gradientWithin (D.lerayPressure (v t)) (closure D.carrier) x
    rw [gradientWithin,fderivWithin_of_mem_nhds (mem_of_superset hm subset_closure),
      ← hk.fderiv_eq,gradient,fderiv_sub (h₁.differentiable (by simp) _)
      (h₂.differentiable (by simp) _),map_sub]
    rfl
  · intro t ht x hx
    have h := T.repair_solenoidal (hq.spatial t) (hz t)
    have he : R t =ᶠ[𝓝 x] T.repair (q t) :=
      (D.isOpen.eventually_mem hx).mono fun _ hy => hl t ht (subset_closure hy)
    rw [Piola.div,he.fderiv_eq,← Piola.div,Piola.div_coords (closure_diff_at h.smooth hx)]
    exact h.div x hx

structure Repair (D : Domain d) (I : Set ℝ) (A : Flow d) extends Potential D I where
  normal : ∀ t ∈ I, ∀ x ∈ frontier D.carrier, ⟪D.normal x,R t x⟫ = D.surfaceDiv (A t) x
  zero : ∀ t ∈ I, A t = 0 → ∀ x ∈ closure D.carrier, R t x = 0

include T in
theorem repair_exists (hA : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0) (a b : ℝ) :
    Nonempty (Repair D (Icc a b) A) := by
  have hs (t) : ContDiff ℝ ∞ (A t) := hA.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  let q := fun t => D.surfaceDiv (A t)
  have hq : D.ScalarFamily q := (surfaceDiv_family (D := D) hA).contDiffOn
  obtain ⟨H,he⟩ := T.potential_exists hq
    (fun t => surfaceDiv_integral_zero (hs t) (ht t)) a b
  refine ⟨H,fun t ht x hx => ?_,fun t ht ha x hx => ?_⟩
  · rw [he t ht (frontier_subset_closure hx),T.repair_normal (hq.spatial t) hx]
  · have hz : q t = 0 := by funext y; simp [q,ha,surfaceDiv]
    rw [he t ht hx,hz,T.repair_zero hx]

end NavierStokes.Domain.TubeWidth
