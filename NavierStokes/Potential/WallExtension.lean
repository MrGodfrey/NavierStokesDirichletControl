module

public import NavierStokes.Potential.WallInvariant

/-!
# Bounded Lipschitz extension and ODE on a compact time interval

The extension only serves Picard–Lindelöf. Invariance keeps the actual
solution inside the domain, independently of any choice of extension.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U : ℝ → Point d → Point d}

private theorem clip_extension {E : Type} [MetricSpace E] {s : Set E} {f : E → Point d}
    {K : ℝ≥0} (hK : LipschitzOnWith K f s) {M : ℝ≥0} (hb : ∀ x ∈ s, ‖f x‖ ≤ M) :
    ∃ (g : E → Point d) (K L : ℝ≥0), LipschitzWith K g ∧ (∀ x, ‖g x‖ ≤ L) ∧ EqOn g f s := by
  obtain ⟨u,hu,he⟩ := ((PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).comp_lipschitzOnWith hK).extend_pi
  let v := fun x i => max (-(M:ℝ)) (min (u x i) (M:ℝ))
  have hv : LipschitzWith (1*K) v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have h : LipschitzWith (1*K) (fun z => u z i) :=
      LipschitzWith.of_dist_le_mul fun a b => (dist_le_pi_dist _ _ i).trans (hu.dist_le_mul _ _)
    have h' := (LipschitzWith.const (-(M:ℝ))).max (h.min (LipschitzWith.const (M:ℝ)))
    simpa only [max_eq_right zero_le,max_eq_left zero_le] using h'.dist_le_mul x y
  let R : ℝ≥0 := (Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ENNReal)).toReal
  have hR : LipschitzWith R (@WithLp.toLp 2 (Fin d → ℝ)) :=
    PiLp.lipschitzWith_toLp 2 (fun _ => ℝ)
  refine ⟨WithLp.toLp 2 ∘ v,_,R*M,hR.comp hv,?_,?_⟩
  · intro x
    have h : ‖v x‖ ≤ M := by
      apply (pi_norm_le_iff_of_nonneg M.2).mpr
      intro i
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨le_max_left _ _,max_le ((neg_nonpos.mpr M.coe_nonneg).trans M.coe_nonneg) (min_le_right _ _)⟩
    have ht := hR.dist_le_mul (v x) 0
    rw [show WithLp.toLp 2 (0 : Fin d → ℝ) = 0 from rfl,dist_zero_right,dist_zero_right] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left h R.2)
  · intro x hx
    ext i
    have h := abs_le.mp (show |f x i| ≤ M by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (f x) i).trans (hb x hx))
    change max (-(M:ℝ)) (min (u x i) (M:ℝ)) = f x i
    rw [← he hx]
    exact (congrArg (max (-(M:ℝ))) (min_eq_left h.2)).trans (max_eq_right h.1)

theorem IsWallField.extension (h : D.IsWallField U) (a b : ℝ) :
    ∃ (V : ℝ → Point d → Point d) (K L : ℝ≥0),
      (∀ t, LipschitzWith K (V t)) ∧ (∀ t x, ‖V t x‖ ≤ L) ∧
      (∀ x, Continuous (fun t => V t x)) ∧
      ∀ t ∈ Icc a b, EqOn (V t) (U t) (closure D.carrier) := by
  have hs : Icc a b ×ˢ closure D.carrier ⊆ (univ : Set ℝ) ×ˢ closure D.carrier :=
    prod_mono (subset_univ _) (Subset.refl _)
  have hc := (isCompact_Icc (a := a) (b := b)).prod D.compact_closure
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    ((locallyLipschitzOn_cylinder (h.smooth.of_le (by simp))).mono hs)
  obtain ⟨M,hM⟩ := h.bounds a b
  obtain ⟨g,k,l,hg,hb,he⟩ := clip_extension hK (M := M) (fun p hp => (hM _ hp.1).2 _ hp.2)
  refine ⟨Function.curry g,k,l,?_,fun t x => hb (t,x),fun x =>
    hg.continuous.comp (continuous_id.prodMk continuous_const),fun t ht x hx => he ⟨ht,hx⟩⟩
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Prod.dist_eq] using hg.dist_le_mul (t,x) (t,y)

/-- On an arbitrary finite open interval solve the ambient equation, then
use nearest-point comparison to show the solution never exits. -/
theorem IsWallField.interval (h : D.IsWallField U) {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b)
    {S : Set (Point d)} (hs : D.WallSet S) {x : Point d} (hx : x ∈ S) :
    ∃ γ : ℝ → Point d, γ t₀ = x ∧ ∀ t ∈ Ioo a b,
      HasDerivAt γ (U t (γ t)) t ∧ γ t ∈ S := by
  obtain ⟨V,K,L,hl,hb,hc,he⟩ := h.extension a b
  let A : ℝ≥0 := ((L:ℝ) * max (b-t₀) (t₀-a)).toNNReal
  have hp : IsPicardLindelof V (⟨t₀,Ioo_subset_Icc_self ht⟩ : Icc a b) x A 0 L K :=
    ⟨fun t _ => (hl t).lipschitzOnWith,fun y _ => (hc y).continuousOn,fun t _ y _ => hb t y,
      by rw [NNReal.coe_zero,sub_zero]; exact Real.le_coe_toNNReal _⟩
  obtain ⟨γ,hγ,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hw (t) (ht' : t ∈ Ioo a b) (y) (hy : y ∈ frontier D.carrier) :
      ⟪D.normal y,V t y⟫ = 0 := by
    rw [he t (Ioo_subset_Icc_self ht') (frontier_subset_closure hy),h.tangent t y hy]
  have hd' t (ht' : t ∈ Ioo a b) :=
    (hd t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  have h0 : γ t₀ ∈ S := by rw [show γ t₀ = x from hγ]; exact hx
  refine ⟨γ,hγ,fun t ht' => ?_⟩
  have hstay : γ t ∈ S := by
    rcases le_total t₀ t with hle|hle
    · have hi : Icc t₀ t ⊆ Ioo a b :=
        fun _ hy => ⟨ht.1.trans_le hy.1,hy.2.trans_lt ht'.2⟩
      exact wall_invariance hs h0 (fun s _ => hl s) (fun s hs => hw s (hi hs))
        (fun s hs => hd' s (hi hs)) hle
    · have hi : Icc t t₀ ⊆ Ioo a b :=
        fun _ hy => ⟨ht'.1.trans_le hy.1,hy.2.trans_lt ht.2⟩
      exact wall_invariance_reverse hs h0 (fun s _ => hl s) (fun s hs => hw s (hi hs))
        (fun s hs => hd' s (hi hs)) hle
  have hsub : S ⊆ closure D.carrier := by
    rcases hs with rfl|rfl
    · exact Subset.rfl
    · exact frontier_subset_closure
  rw [← he t (Ioo_subset_Icc_self ht') (hsub hstay)]
  exact ⟨hd' t ht',hstay⟩

end NavierStokes.Domain
