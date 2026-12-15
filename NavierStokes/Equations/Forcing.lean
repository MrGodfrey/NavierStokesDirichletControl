module

public import NavierStokes.Equations.Tracking
import Mathlib.Tactic.Linarith

/-!
# Compact control support and free initial intervals

The compactly supported control of a tracking solution vanishes on an
initial time interval. Thus Theorem 1.3 would already imply local free
existence from every H state, without selecting a new continuation.
The lemmas below also apply at the terminal end of a supported force.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes

variable {d : ℕ} {a b s t : ℝ} {ω₀ : Set (Point d)} {ζ : SpaceTime d → ℝ}

theorem InteriorControl.zero_outside (h : InteriorControl ω₀ a b ζ)
    (ht : t ∉ Ioo a b) (x : Point d) : ζ (t,x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun hx => ht (h.2.2 hx).1

theorem InteriorControl.gap (h : InteriorControl ω₀ a b ζ) {q : ℝ} (hq : q ∉ Ioo a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Metric.ball q δ, ∀ x : Point d, ζ (t,x) = 0 := by
  have hc : IsClosed (Prod.fst '' tsupport ζ) :=
    (h.2.1.isCompact.image continuous_fst).isClosed
  have hn : q ∈ (Prod.fst '' tsupport ζ)ᶜ := by
    rintro ⟨z,hz,rfl⟩
    exact hq (h.2.2 hz).1
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp hc.isOpen_compl q hn
  exact ⟨δ,hδ,fun t ht x => image_eq_zero_of_notMem_tsupport fun hx =>
    hb ht ⟨(t,x),hx,rfl⟩⟩

theorem InteriorControl.initial_gap (h : InteriorControl ω₀ a b ζ)
    (hs : a < s) : ∃ r ∈ Ioo a s, ∀ t ∈ Icc a r, ∀ x : Point d, ζ (t,x) = 0 := by
  obtain ⟨δ,hδ,hg⟩ := h.gap (left_notMem_Ioo (a := a) (b := b))
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hs (lt_add_of_pos_right a hδ))
  obtain ⟨hrs,hrδ⟩ := lt_min_iff.mp hr'
  refine ⟨r,⟨hr,hrs⟩,fun t ht => hg t ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith only [ht.2,hrδ]

namespace Domain

variable {D : Domain d} {x : D.Velocity} {u : D.Path} {f f' : Force d}

/-- No endpoints are used to test the distributional equation. -/
theorem Momentum.congr_force {p : D.Pressure a b} (h : Momentum u f p)
    (he : ∀ t ∈ Ioo a b, ∀ y, f (t,y) = f' (t,y)) : Momentum u f' p := by
  intro i φ
  obtain ⟨hi,ht,hp⟩ := h i φ
  have hfun : ∀ᵐ r ∂timeMeasure a b, tested u f i φ r = tested u f' i φ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    funext y
    rw [tested, tested, he r hr]
  have hI : (fun r => ∫ y, tested u f i φ r y ∂D.bulk) =ᵐ[timeMeasure a b]
      fun r => ∫ y, tested u f' i φ r y ∂D.bulk :=
    hfun.mono fun _ heq => congrArg (fun g => ∫ y, g y ∂D.bulk) heq
  refine ⟨?_,ht.congr hI,(integral_congr_ae hI).symm.trans hp⟩
  filter_upwards [hi,hfun] with r hr heq
  rwa [← heq]

theorem EnergyFrom.congr_force {g : ℝ → D.Derivs (Point d)} (h : D.EnergyFrom u g f s b)
    (ha : a ≤ s) (he : ∀ t ∈ Ioo a b, ∀ y, f (t,y) = f' (t,y)) : D.EnergyFrom u g f' s b := by
  intro t ht
  have hp : (∫ r in Ioc s t, D.power u f r) = ∫ r in Ioc s t, D.power u f' r := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [power, he r (Ioo_subset_Ioo ha ht.2 hr)]
  rw [← hp]
  exact h t ht

theorem LerayHopf.congr_force (h : D.LerayHopf x f u a b)
    (he : ∀ t ∈ Ioo a b, ∀ y, f (t,y) = f' (t,y)) : D.LerayHopf x f' u a b where
  initial := h.initial
  strong_initial := h.strong_initial
  weak := h.weak
  values := h.values
  bounded := h.bounded
  dirichlet := h.dirichlet
  momentum := by
    obtain ⟨p,hp⟩ := h.momentum
    exact ⟨p,hp.congr_force he⟩
  spatial_work := by
    filter_upwards [h.spatial_work, ae_restrict_mem measurableSet_Ioo] with r hr ht
    simp only [he r ht] at hr
    exact hr
  work := by
    apply h.work.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [power, he r hr]
  energy := by
    obtain ⟨g,hg,hi,hl⟩ := h.energy
    refine ⟨g,hg,hi.congr_force le_rfl he,?_⟩
    filter_upwards [hl,ae_restrict_mem measurableSet_Ioo] with r hr ht
    exact hr.congr_force ht.1.le he

theorem LerayHopf.initial_free {e : Point d} {T τ : ℝ}
    (h : D.LerayHopf x (scalarForce e ζ) u 0 T)
    (hc : InteriorControl ω₀ 0 τ ζ) (ht : 0 < t) (htT : t ≤ T) :
    ∃ r ∈ Ioo 0 t, D.Free u 0 r := by
  obtain ⟨r,hr,hz⟩ := hc.initial_gap ht
  refine ⟨r,hr,?_⟩
  rw [Free, h.initial]
  apply (h.shorten (hr.2.le.trans htT)).congr_force
  intro q hq y
  simp only [scalarForce, hz q (mem_Icc_of_Ioo hq), zero_smul, Pi.zero_apply]

end Domain

namespace Targets

/-- The prescribed reference here is the proven rest solution. -/
theorem InteriorTracking.local_free (track : InteriorTracking) (hd : d = 2 ∨ d = 3)
    (D : Domain d) {x : D.Velocity} (hx : x ∈ D.H) {T : ℝ} (hT : 0 < T) :
    ∃ r ∈ Ioo 0 T, ∃ v : D.Path, D.Free v 0 r ∧ v 0 = x := by
  have hd' : 0 < d := by rcases hd with rfl | rfl <;> decide
  let e := axis (⟨0,hd'⟩ : Fin d)
  have he : ‖e‖ = 1 := by simp [e,axis]
  have hω : D.IsInteriorControl D.carrier := ⟨D.connected.nonempty,D.isOpen,Subset.rfl⟩
  obtain ⟨ζ,u,hζ,hu,_⟩ := track d hd D e he _ hω (T/2) T
    (half_pos hT) (half_lt_self hT) x hx 0 (D.free_zero _ _)
  obtain ⟨r,hr,hf⟩ := hu.initial_free hζ hT le_rfl
  exact ⟨r,hr,u,hf,hu.initial⟩

theorem InteriorTracking.localFreeOnV (track : InteriorTracking) (hd : d = 2 ∨ d = 3)
    (D : Domain d) : D.LocalFreeOnV := by
  intro y hy
  obtain ⟨r,hr,v,hv,h₀⟩ := track.local_free hd D hy.1 zero_lt_one
  exact ⟨r,hr.1,v,hv,h₀⟩

end Targets
end NavierStokes
