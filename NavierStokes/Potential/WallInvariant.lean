module

public import NavierStokes.Potential.WallBounds
public import NavierStokes.Spaces.HighWallTrace
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Invariance under a tangent vector field

At a nearest point use any curve with the prescribed velocity. Comparing
the trajectory to this curve bounds the right slope of its distance to
the compact set. This proves invariance for the closed domain and for
the wall by the same Grönwall argument.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace NavierStokes.Domain

variable {d : ℕ} {S : Set (Point d)} {a b : ℝ} {U : ℝ → Point d → Point d}
  {γ : ℝ → Point d} {K : ℝ≥0}

theorem tangent_invariance (hc : IsCompact S) (ha : γ a ∈ S)
    (hl : ∀ t ∈ Ico a b, LipschitzWith K (U t))
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (U t (γ t)) t)
    (ht : ∀ t ∈ Ico a b, ∀ y ∈ S, ∃ c : ℝ → Point d,
      c t = y ∧ HasDerivAt c (U t y) t ∧ ∀ᶠ s in 𝓝 t, c s ∈ S) :
    ∀ t ∈ Icc a b, γ t ∈ S := by
  let f := fun t => infDist (γ t) S
  have hne : S.Nonempty := ⟨_,ha⟩
  have hf : ContinuousOn f (Icc a b) := (continuous_infDist_pt _).comp_continuousOn
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
  have hs (t) (h : t ∈ Ico a b) (r : ℝ) (hr : K * f t < r) :
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (f z - f t) < r := by
    obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hne (γ t)
    obtain ⟨c,hc',hc'',hmem⟩ := ht t h y hy
    have hb : ‖U t (γ t) - U t y‖ < r := by
      rw [← dist_eq_norm]
      apply lt_of_le_of_lt ((hl t h).dist_le_mul _ _)
      rwa [← he]
    have H := ((hd t (Ico_subset_Icc_self h)).sub hc'').hasDerivWithinAt.liminf_right_slope_norm_le hb
    refine (H.and_eventually ((hmem.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).mono ?_
    rintro z ⟨hz,hz',htz⟩
    simp only [Pi.sub_apply,hc',← dist_eq_norm] at hz
    apply lt_of_le_of_lt _ hz
    unfold f
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (infDist_le_dist_of_mem hz') le_rfl)
      (inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt htz)))
  have h0 : f a ≤ 0 := (infDist_zero_of_mem ha).le
  intro t h
  have hh := le_gronwallBound_of_liminf_deriv_right_le hf hs h0
    (K := K) (ε := 0) (fun _ _ => by simp) t h
  rw [gronwallBound_ε0_δ0] at hh
  rw [← hc.isClosed.closure_eq,mem_closure_iff_infDist_zero hne]
  exact le_antisymm hh infDist_nonneg

variable {D : Domain d}

def WallSet (D : Domain d) (S : Set (Point d)) : Prop :=
  S = closure D.carrier ∨ S = frontier D.carrier

theorem WallSet.compact (h : D.WallSet S) : IsCompact S := by
  rcases h with rfl|rfl
  · exact D.compact_closure
  · exact D.compact_boundary

theorem WallSet.curve (h : D.WallSet S) {y v : Point d} (hy : y ∈ S)
    (hv : y ∈ frontier D.carrier → ⟪D.normal y,v⟫ = 0) (t : ℝ) :
    ∃ c : ℝ → Point d, c t = y ∧ HasDerivAt c v t ∧ ∀ᶠ s in 𝓝 t, c s ∈ S := by
  by_cases hw : y ∈ frontier D.carrier
  · obtain ⟨c,hc,hd,he⟩ := wall_curve hw (hv hw)
    have hs : frontier D.carrier ⊆ S := by
      rcases h with rfl|rfl
      · exact frontier_subset_closure
      · exact Subset.rfl
    let u := fun s => s - t
    have h0 : u t = 0 := sub_self _
    have hu : HasDerivAt u 1 t := (hasDerivAt_id' t).sub_const t
    rw [← h0] at hd he
    exact ⟨c ∘ u,by simp [h0,hc],by simpa using hd.scomp t hu,
      (hu.continuousAt.tendsto.eventually he).mono fun _ hx => hs hx⟩
  rcases h with rfl|rfl
  · have hi : y ∈ interior D.carrier := by_contra fun hn => hw ⟨hy,hn⟩
    let c := fun s : ℝ => y + (s-t) • v
    have hd : HasDerivAt c v t := by
      simpa [c] using (((hasDerivAt_id' t).sub_const t).smul_const v).const_add y
    have h0 : c t = y := by simp [c]
    refine ⟨c,h0,hd,?_⟩
    exact hd.continuousAt (show closure D.carrier ∈ 𝓝 (c t) from
      h0.symm ▸ mem_of_superset (mem_interior_iff_mem_nhds.mp hi) subset_closure)
  · exact (hw hy).elim

theorem wall_invariance (h : D.WallSet S) (hγ : γ a ∈ S)
    (hl : ∀ t ∈ Icc a b, LipschitzWith K (U t))
    (hw : ∀ t ∈ Icc a b, ∀ x ∈ frontier D.carrier, ⟪D.normal x,U t x⟫ = 0)
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (U t (γ t)) t) (hab : a ≤ b) : γ b ∈ S :=
  tangent_invariance h.compact hγ (fun t ht => hl t (Ico_subset_Icc_self ht)) hd
    (fun t ht y hy => h.curve hy (hw t (Ico_subset_Icc_self ht) y) t) b ⟨hab,le_rfl⟩

theorem wall_invariance_reverse (h : D.WallSet S) (hγ : γ a ∈ S)
    (hl : ∀ t ∈ Icc b a, LipschitzWith K (U t))
    (hw : ∀ t ∈ Icc b a, ∀ x ∈ frontier D.carrier, ⟪D.normal x,U t x⟫ = 0)
    (hd : ∀ t ∈ Icc b a, HasDerivAt γ (U t (γ t)) t) (hab : b ≤ a) : γ b ∈ S := by
  let V := fun t x => -U (-t) x
  have hm t (ht : t ∈ Icc (-a) (-b)) : -t ∈ Icc b a := by
    obtain ⟨h₁,h₂⟩ := ht
    constructor <;> linarith
  have he := wall_invariance (γ := fun t => γ (-t)) (a := -a) (b := -b)
    (U := V) (K := K) h (by simpa) (fun t ht => (hl _ (hm t ht)).neg)
    (fun t ht x hx => by simp [V,inner_neg_right,hw _ (hm t ht) x hx])
    (fun t ht => by simpa [V,Function.comp_def] using
      (hd _ (hm t ht)).scomp t (hasDerivAt_id' t).neg) (neg_le_neg hab)
  simpa using he

end NavierStokes.Domain
