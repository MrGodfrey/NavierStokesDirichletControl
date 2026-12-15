module

public import NavierStokes.Potential.MotionExpansion

/-! # Compactly supported control and the exact reference residual -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain.ReturnMotion.Material

variable {d : ℕ} [NeZero d] {D : Domain d} {B C K ω₀ : Set (Point d)} {M : D.ReturnMotion B C K}
  {w₀ w : Point d → Point d} (P : M.Material w₀ w) {φ : ℝ → Point d → ℝ}
  {x : Point d} {s ε : ℝ}

/-- Active times on the unscaled clock. -/
def active (φ : ℝ → Point d → ℝ) :=
  tsupport M.U ∪ tsupport φ ∪ Prod.fst '' tsupport (Function.uncurry P.source)

omit [NeZero d] in
theorem active_closed (φ : ℝ → Point d → ℝ) : IsClosed (P.active φ) :=
  ((isClosed_tsupport _).union (isClosed_tsupport _)).union
    ((P.source_hasCompactSupport.image continuous_fst).isClosed)

omit [NeZero d] in
theorem active_inside (hp : tsupport φ ⊆ Ioo 0 1) : P.active φ ⊆ Ioo 0 1 := by
  rintro _ ((h|h)|⟨p,h,rfl⟩)
  · exact M.support h
  · exact hp h
  · exact (P.source_inside h).1

theorem inactive (hs : s ∉ P.active φ) (hx : x ∈ D.carrier) :
    fastest M φ s x = 0 ∧ P.fast s x = 0 := by
  have hu : s ∉ tsupport M.U := fun h => hs (.inl (.inl h))
  have hp : s ∉ tsupport φ := fun h => hs (.inl (.inr h))
  have hz : P.source s x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry P.source) (x := (s,x))
      (fun h => hs (.inr ⟨(s,x),h,rfl⟩))
  refine ⟨fastest_zero M hu hp x,?_⟩
  have he := P.v_lie s hx
  rw [fast,D.vectorLaplace_eq _ hx]
  simpa [hz,image_eq_zero_of_notMem_tsupport hu] using he

def force (φ : ℝ → Point d → ℝ) (ε : ℝ) (z : SpaceTime d) : Point d :=
  D.carrier.indicator
    (D.closedNS (P.reference ε) (P.pressure φ ε) z.1 - P.remainder (z.1/ε)) z.2

theorem force_eq (φ : ℝ → Point d → ℝ) (ε t : ℝ) (hx : x ∈ D.carrier) :
    P.force φ ε (t,x) =
      D.pointNS (P.reference ε) (P.pressure φ ε) t x - P.remainder (t/ε) x := by
  rw [force,indicator_of_mem hx,Pi.sub_apply,D.closedNS_eq _ _ _ hx]

theorem resref (φ : ℝ → Point d → ℝ) (ε t : ℝ) (hx : x ∈ D.carrier) :
    D.pointNS (P.reference ε) (P.pressure φ ε) t x =
      P.force φ ε (t,x) + P.remainder (t/ε) x := by
  rw [P.force_eq φ ε t hx,sub_add_cancel]

theorem force_localized (hφ : D.TimePotential B M.U φ) (ε : ℝ) :
    tsupport (P.force φ ε) ⊆ ((fun t => t/ε) ⁻¹' P.active φ) ×ˢ (closure B ∪ closure C) := by
  refine closure_minimal ?_ (((P.active_closed φ).preimage (continuous_id.div_const ε)).prod
    (isClosed_closure.union isClosed_closure))
  rintro ⟨t,x⟩ hp
  have hx : x ∈ D.carrier := by
    by_contra hn
    exact hp (indicator_of_notMem hn _)
  change P.force φ ε (t,x) ≠ 0 at hp
  rw [P.force_eq φ ε t hx] at hp
  constructor
  · by_contra hn
    obtain ⟨h₁,h₂⟩ := P.inactive (s := t/ε) (φ := φ) hn hx
    rw [P.expansion hφ ε t hx,h₁,h₂,smul_zero,smul_zero,zero_add,zero_add,sub_self] at hp
    contradiction
  · by_contra hn
    exact hp (sub_eq_zero.mpr (P.expansion_outside hφ ε t hx
      (fun h => hn (.inl h)) (fun h => hn (.inr (subset_closure h)))))

theorem force_inside (hφ : D.TimePotential B M.U φ) (hp : tsupport φ ⊆ Ioo 0 1)
    (hε : 0 < ε) (hb : closure B ⊆ ω₀) (hc : closure C ⊆ ω₀) :
    tsupport (P.force φ ε) ⊆ Ioo 0 ε ×ˢ ω₀ := by
  rintro ⟨t,x⟩ hz
  obtain ⟨ht,hx⟩ := P.force_localized hφ ε hz
  have hy : t/ε ∈ Ioo 0 1 := P.active_inside hp ht
  exact ⟨⟨(div_pos_iff_of_pos_right hε).mp hy.1,(div_lt_one hε).mp hy.2⟩,union_subset hb hc hx⟩

theorem force_compact (hφ : D.TimePotential B M.U φ) (hp : tsupport φ ⊆ Ioo 0 1)
    (hε : 0 < ε) (hb : closure B ⊆ D.carrier) (hc : closure C ⊆ D.carrier) :
    HasCompactSupport (P.force φ ε) :=
  (isCompact_Icc.prod D.compact_closure).of_isClosed_subset (isClosed_tsupport _)
    ((P.force_inside hφ hp hε hb hc).trans (prod_mono Ioo_subset_Icc_self subset_closure))

theorem force_smooth (hφ : D.TimePotential B M.U φ)
    (ε : ℝ) (hb : closure B ⊆ D.carrier) (hc : closure C ⊆ D.carrier) :
    ContDiff ℝ ∞ (P.force φ ε) := by
  have hr := P.remainder_smooth.comp
    (((contDiff_fst.div_const ε).prodMk contDiff_snd).contDiffOn
      (s := (univ : Set ℝ) ×ˢ closure D.carrier)) (fun _ hz => ⟨mem_univ _,hz.2⟩)
  have h := (D.closedNS_joint (P.reference_smooth ε) (P.pressure_smooth hφ ε)).sub hr
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport (P.force φ ε)
  · have hx := union_subset hb hc (P.force_localized hφ ε hz).2
    have hm : univ ×ˢ D.carrier ∈ 𝓝 z :=
      (isOpen_univ.prod D.isOpen).mem_nhds ⟨mem_univ _,hx⟩
    apply (h.contDiffAt (mem_of_superset hm (prod_mono (Subset.refl _) subset_closure))).congr_of_eventuallyEq
    filter_upwards [hm] with y hy
    exact indicator_of_mem hy.2 _
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)

end NavierStokes.Domain.ReturnMotion.Material
