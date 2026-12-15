module

public import NavierStokes.BoundaryEntry.Product
public import NavierStokes.BoundaryEntry.Time
public import NavierStokes.BoundaryLocal.StrongState
public import NavierStokes.Remainder.Evolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Short-time data for comparing two strong trajectories -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain Stokes

variable {d : ℕ} {D : Domain d} {a b s r M R K L : ℝ} {u : D.Path}

/-- Only the traces in L², a form bound, two integrated bounds and the
resulting one-sided modulus of continuity are needed for the splice. -/
structure Track (D : Domain d) (a b : ℝ) (u : D.Path) (K r : ℝ) : Prop where
  nonneg : 0 ≤ K
  regular : ∃ U : ℝ → D.vectorSobolev 2, TimeBound a b U r ∧
    ∀ᵐ t ∂timeMeasure a b, D.vectorSobolevEmbed 2 (U t) = u t ∧
      ‖D.vectorSobolevJet 1 (U t)‖ ≤ K
  modulus : ∀ t ∈ Icc a b, ‖u t - u a‖ ≤ Real.sqrt (b-a)*r

theorem Track.mono (h : Track D a b u K r) (hK : K ≤ L) (hr : r ≤ R) :
    Track D a b u L R := by
  obtain ⟨U,hU,he⟩ := h.regular
  exact ⟨h.nonneg.trans hK,⟨U,hU.mono hr,he.mono fun t ht => ⟨ht.1,ht.2.trans hK⟩⟩,
    fun t ht => (h.modulus _ ht).trans (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _))⟩

theorem Track.sub {v : D.Path} (h : Track D a b u K r) (k : Track D a b v L R) :
    Track D a b (u-v) (K+L) (r+R) := by
  obtain ⟨U,hU,he⟩ := h.regular
  obtain ⟨V,hV,hf⟩ := k.regular
  refine ⟨add_nonneg h.nonneg k.nonneg,⟨U-V,hU.sub hV,?_⟩,fun t ht => ?_⟩
  · filter_upwards [he,hf] with t ht hs
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,map_sub,ht.1,hs.1]
    exact ⟨rfl,(norm_sub_le _ _).trans (add_le_add ht.2 hs.2)⟩
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (h.modulus _ ht) (k.modulus _ ht))

theorem Track.restrict [NeZero d] {Γ : Set (Point d)} (E : D.Enlargement Γ)
    {w : E.G.Path} (h : Track E.G a b w K r) : Track D a b (E.restrict ∘ w) K r := by
  obtain ⟨U,hU,he⟩ := h.regular
  refine ⟨h.nonneg,⟨E.restrictVector 2 ∘ U,
    hU.dominated ((E.restrictVector 2).continuous.comp_aestronglyMeasurable
      hU.mem.aestronglyMeasurable) (ae_of_all _ fun _ => E.restrictVector_norm _ _),?_⟩,?_⟩
  · filter_upwards [he] with t ht
    have heq : D.vectorSobolevJet 1 (E.restrictVector 2 (U t)) =
        E.restrictH1 (E.G.vectorSobolevJet 1 (U t)) := by
      apply D.H1Embed_injective
      change (D.vectorSobolevJet 1 _).val.fst = E.restrict (E.G.vectorSobolevJet 1 _).val.fst
      rw [D.vectorSobolevJet_apply,E.G.vectorSobolevJet_apply,E.restrictVector_apply]
    rw [Function.comp_apply,Function.comp_apply,E.restrictVector_apply,ht.1,heq]
    exact ⟨rfl,(E.restrictH1_norm _).trans ht.2⟩
  intro t ht
  rw [Function.comp_apply,Function.comp_apply,← map_sub]
  exact (E.restrict_norm _).trans (h.modulus _ ht)

variable [NeZero d] {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {f e g : D.Path} {x : D.VGraph} {w : ℝ → D.VGraph}

theorem track_of_solution (h : Strong.Solution D.massInclusion N a b x f w e g)
    (hK : 0 ≤ K) (hw : ∀ t ∈ Icc a b, ‖w t‖ ≤ K)
    (he : TimeBound a b e r) (hg : TimeBound a b g R) :
    Track D a b (D.massInclusion ∘ w) K (r+‖shiftedH2 D‖*R) := by
  have hR := hg.nonneg
  have he' := he.nonneg
  refine ⟨hK,⟨shiftedH2 D ∘ g,(hg.map _).mono (le_add_of_nonneg_left he'),?_⟩,?_⟩
  · filter_upwards [h.adjoint,ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have ha : D.VAdjoint (g t) = w t := ht
    have hU : D.vectorSobolevJet 1 (shiftedH2 D (g t)) = D.toH1Graph (w t) := by
      apply D.H1Embed_injective
      change (D.vectorSobolevJet 1 _).val.fst = D.massInclusion (w t)
      rw [D.vectorSobolevJet_apply,shiftedH2_apply,ha]
    rw [Function.comp_apply,Function.comp_apply,hU,shiftedH2_apply,ha]
    exact ⟨rfl,hw _ (Ioo_subset_Icc_self ht')⟩
  intro t ht
  obtain ⟨hm,hr⟩ := he
  have hi := hm.mono_measure (timeMeasure_mono le_rfl ht.2)
  have hj := (norm_integral_le_integral_norm _).trans (Smoothing.L1_bound hi)
  have hv : (timeMeasure a t).real univ = t-a := by
    simp only [timeMeasure,measureReal_def,Measure.restrict_apply_univ]
    exact Real.volume_real_Ioo.trans (max_eq_left (sub_nonneg.mpr ht.1))
  rw [hv,Lp.norm_toLp] at hj
  rw [Lp.norm_toLp] at hr
  rw [Function.comp_apply,Function.comp_apply,h.initial,h.primitive t ht,add_sub_cancel_left,
    integral_Ioc_eq_integral_Ioo]
  exact hj.trans (mul_le_mul (Real.sqrt_le_sqrt (by linarith only [ht.2]))
    ((ENNReal.toReal_mono hm.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (timeMeasure_mono (le_refl a) ht.2))).trans
        (hr.trans (le_add_of_nonneg_right (by positivity)))) (by positivity) (by positivity))

theorem tracks (h : Strong.Solution D.massInclusion N a b x f w e g) (hab : a ≤ b) :
    ∃ K : ℝ, Track D a b (D.massInclusion ∘ w) K K ∧ ∀ r : ℝ, 0 < r →
      ∀ᶠ s in 𝓝 a, s ∈ Icc a b → Track D a s (D.massInclusion ∘ w) K r := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous
  have hm := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab))
  let R := ‖h.rate.toLp e‖ + ‖shiftedH2 D‖ * ‖h.elliptic.toLp g‖
  refine ⟨max M R,(track_of_solution h hm hM ⟨h.rate,le_rfl⟩ ⟨h.elliptic,le_rfl⟩).mono
    (le_max_left ..) (le_max_right ..),?_⟩
  intro r hr
  let δ := r / (1+‖shiftedH2 D‖)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [TimeBound.small hab h.rate hδ,TimeBound.small hab h.elliptic hδ]
    with s hs ht hs'
  have hh := ((Remainder.Evolution.of_solution h).restrict le_rfl hs'.1 hs'.2).to_solution
  exact (track_of_solution hh hm (fun _ h' => hM _ ⟨h'.1,h'.2.trans hs'.2⟩)
    (hs hs') (ht hs')).mono (le_max_left ..) (by
      rw [← one_add_mul,show (1+‖shiftedH2 D‖)*δ = r from
        mul_div_cancel₀ _ (by positivity) ])

end NavierStokes.Linear.Boundary.Entry
