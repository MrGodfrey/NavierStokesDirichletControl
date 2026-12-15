module

public import NavierStokes.BoundaryLocal.ControlProduct
public import NavierStokes.Equations.EnlargeSmooth
import Mathlib.Tactic.Linarith

/-! # A smooth ambient lifting of the wall control with a strict time window -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {Γ : Set (Point d)} (E : D.Enlargement Γ)
    {a h σ : ℝ} {u : E.G.Path}

structure Wall (a h σ : ℝ) (u : E.G.Path) (g : SpaceTime d → Point d) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  support : tsupport g ⊆ Icc (a+σ) (a+7*h/8) ×ˢ univ
  wall : ∀ i, D.wallSupport (fun p => g p i) ⊆ Icc (a+σ) (a+7*h/8) ×ˢ closure E.patch
  bulk : ∀ t, (fun x => g (t,x)) =ᵐ[D.bulk] ⇑(cutoff a h σ t • E.restrict (u t))
  values : EqOn g (fun p => cutoff a h σ p.1 • field u p)
    (Icc (a+σ) (a+7*h/8) ×ˢ closure D.carrier)

theorem interior_time (hσ : 0 < σ) (hs : σ ≤ h/12) :
    Icc (a+σ) (a+7*h/8) ⊆ Ioo a (a+h) :=
  fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem wall_exists (hσ : 0 < σ) (hs : σ ≤ h/12)
    (hu : ∀ k, SmoothOrder E.G k u (Ioo a (a+h)))
    (hv : ∀ t ∈ Ioo a (a+h), u t ∈ E.G.V) :
    ∃ g, Wall E a h σ u g := by
  let J := Icc (a+σ) (a+7*h/8)
  have hi : J ⊆ Ioo a (a+h) := interior_time hσ hs
  have ht : tsupport (cutoff a h σ) ⊆ J := cutoff_support hσ hs
  obtain ⟨f,hf,hc,he⟩ := D.extend_cylinder
    ((field_smooth isOpen_Ioo hu).mono (prod_mono hi (closure_mono E.sub)))
  let g := fun p : SpaceTime d => cutoff a h σ p.1 • f p
  have hg : EqOn g (fun p => cutoff a h σ p.1 • field u p) (J ×ˢ closure D.carrier) :=
    fun p hp => congrArg (cutoff a h σ p.1 • ·) (he hp).symm
  have hn (p : SpaceTime d) (hp : g p ≠ 0) : p.1 ∈ J := by
    apply ht
    apply subset_tsupport
    intro hz
    exact hp (by simp [g,hz])
  refine ⟨g,((cutoff_smooth _ _ _).comp contDiff_fst).smul hf,
    hc.smul_left (f := fun p : SpaceTime d => cutoff a h σ p.1),
    closure_minimal (fun p hp => ⟨hn p hp,mem_univ _⟩) (isClosed_Icc.prod isClosed_univ),
    ?_,?_,hg⟩
  · intro i
    refine closure_minimal ?_ (isClosed_Icc.prod isClosed_closure)
    intro p hp
    have hz : g p ≠ 0 := by
      intro h
      exact hp.2 (by simp [h])
    have hj := hn p hz
    refine ⟨hj,subset_closure ?_⟩
    by_contra ho
    have hzero := field_boundary_zero hu (hi hj) (hv _ (hi hj)) (E.common_wall hp.1 ho)
    change field u p = 0 at hzero
    exact hz ((hg ⟨hj,frontier_subset_closure hp.1⟩).trans (by simp [hzero]))
  intro t
  by_cases hm : t ∈ J
  · refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
      (field_ae hu (hi hm)).filter_mono (ae_mono E.bulk_le),E.restrict_ae (u t)] with x hx ha hb
    simp only [hg (show (t,x) ∈ J ×ˢ closure D.carrier from ⟨hm,subset_closure hx⟩),ha,Pi.smul_apply,hb]
  have hz : cutoff a h σ t = 0 := image_eq_zero_of_notMem_tsupport fun hs => hm (ht hs)
  simp only [g,hz,zero_smul]
  exact (Lp.coeFn_zero _ _ _).symm

end NavierStokes.Linear.Boundary
