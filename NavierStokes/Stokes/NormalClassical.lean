module

public import NavierStokes.Stokes.NormalPath

/-! # Classical time and space derivatives on a regular window -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Strong

open Domain

variable {n : ℕ} [NeZero n] {D : Domain n} {u f : D.Path} {a b t : ℝ} {I : Set ℝ}

def partialOn (D : Domain n) (i : Fin n) (g : Point n → ℝ) (x : Point n) : ℝ :=
  fderivWithin ℝ g (closure D.carrier) x (axis i)

theorem partialOn_rep {g : List (Fin n) → D.Bulk ℝ} (hg : D.GradTower g)
    (l : List (Fin n)) (i : Fin n) :
    EqOn (partialOn D i (D.highRep (g l))) (D.highRep (g (i::l))) (closure D.carrier) :=
  fun _ hx => hg.highRep_axis l hx i

theorem partialOn_twice {g : List (Fin n) → D.Bulk ℝ} (hg : D.GradTower g)
    (l : List (Fin n)) (i j : Fin n) :
    EqOn (partialOn D i (partialOn D j (D.highRep (g l))))
      (D.highRep (g (i::j::l))) (closure D.carrier) := by
  intro x hx
  rw [partialOn,fderivWithin_congr' (partialOn_rep hg l j) hx,hg.highRep_axis _ hx]

theorem field_time (ho : IsOpen I) (h : ∀ k, SmoothOrder D k u I)
    (ht : t ∈ I) {x : Point n} (hx : x ∈ closure D.carrier) (i : Fin n) :
    HasDerivAt (fun s => field u (s,x) i) (D.highRep (D.componentBulk i (deriv u t)) x) t := by
  obtain ⟨g,hg,he⟩ := component_tower h i
  have hd : DifferentiableAt ℝ u t := by
    obtain ⟨U,hU,hE⟩ := h 0
    exact (((D.vectorSobolevEmbed 0).contDiff.comp_contDiffOn hU).congr
      (f₁ := u) (fun _ hs => (hE _ hs).symm)).differentiableOn
        (by simp) |>.differentiableAt (ho.mem_nhds ht)
  have hv : dt g t [] = D.componentBulk i (deriv u t) :=
    (hg.hasDeriv ho ht []).unique (((D.componentBulk i).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).congr_of_eventuallyEq (eventually_of_mem (ho.mem_nhds ht) he))
  have hy : HasDerivAt (fun s => (s,x)) ((1,0) : SpaceTime n) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hm : ∀ᶠ s in 𝓝 t, (s,x) ∈ I ×ˢ closure D.carrier :=
    eventually_of_mem (ho.mem_nhds ht) fun _ hs => ⟨hs,hx⟩
  have hz := (hg.joint_deriv ho [] (p := (t,x)) ⟨ht,hx⟩).comp_hasDerivAt t hy
    hm
  have h0 : jointDiff g [] (t,x) (1,0) = D.highRep (D.componentBulk i (deriv u t)) x := by
    simp [jointDiff,joint,hv]
  rw [h0] at hz
  refine hz.congr_of_eventuallyEq (eventually_of_mem (ho.mem_nhds ht) fun s hs => ?_)
  simp only [field_apply,Function.comp_apply,joint,he s hs]

omit [NeZero n] in
theorem highRep_zero {F : Point n → ℝ} (hc : ContinuousOn F (closure D.carrier))
    (ha : F =ᵐ[D.bulk] 0) {x : Point n} (hx : x ∈ closure D.carrier) : F x = 0 := by
  have he : F =ᵐ[D.bulk] ⇑(0 : D.Bulk ℝ) := ha.trans (Lp.coeFn_zero _ _ _).symm
  have h₁ := highRep_eq isOpen_univ (hc.mono inter_subset_left)
    (he.mono fun y hy _ => hy) ⟨hx,mem_univ x⟩
  have h₂ := highRep_eq (D := D) isOpen_univ (f := fun _ => (0:ℝ)) continuousOn_const
    ((Lp.coeFn_zero ℝ 2 D.bulk).symm.mono fun y hy _ => hy) ⟨hx,mem_univ x⟩
  exact h₁.symm.trans h₂

end NavierStokes.Strong
