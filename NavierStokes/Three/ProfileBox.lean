module

public import NavierStokes.Three.ProfilePack
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite-order bounds for moment-free box data

A single normalized stress decomposition for disjoint time slots suffices.
Its spatial frequencies and number of waves are shared by every slot.
The cutoff is applied after pulling a slot back to normalized time. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Linear Linear.Smoothing Stress Stress.Smooth Stress.Line Iteration BoxVolume

variable {D : Domain 3} {l r : Fin 3 → ℝ} {K : Set (Point 3)} {T : Set ℝ}

private theorem time_cutoff (ht : IsCompact T) (hi : T ⊆ Ioo 0 (2/3)) :
    ∃ χ : Smooth ℝ, HasCompactSupport χ.val ∧ HasCompactSupport (χ^2).val ∧
      tsupport χ.val ⊆ Ioo (0:ℝ) (2/3) ∧ ∀ t ∈ T, χ.val t = 1 := by
  obtain ⟨f,V,hf,hc,hs,_,_,hv,he⟩ := smooth_plateau ht isOpen_Ioo hi
  refine ⟨⟨f,hf⟩,hc,hc.mono ?_,hs,fun t ht => he t (hv ht)⟩
  intro t ht h
  change f t = 0 at h
  exact ht (by change f t ^ 2 = 0; simp [h])

theorem small_profiles_jets (hlr : ∀ i, l i < r i)
    (hQ : region l r ⊆ D.carrier) (ht : IsCompact T) (hi : T ⊆ Ioo 0 (2/3))
    (hk : IsCompact K) (hq : K ⊆ region l r) (k : ℕ) :
    ∃ n : ℕ, ∃ ε M : ℝ, 0 < ε ∧ 1 ≤ M ∧ ∀ f : Body,
      (∀ i, Supported (T ×ˢ K) (f i)) → (∀ i, Full n (f i).val ε) →
      (∀ t p, Rotation.moment D f t p = 0) →
      JetResponse D (Ioo 0 (2/3)) (region l r) k M f := by
  obtain ⟨s⟩ := schedule_exists (L := 1) zero_lt_one (p := fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => 1)
  by_contra! hn
  have bad (j : ℕ) := hn (s.m j) ((s.h j)^(s.m j+1)) ((j:ℝ)+1)
    (pow_pos (s.length j).1 _) (by simp)
  choose f hs hb hm hh using bad
  obtain ⟨G,hg,hz,he⟩ := packing_moments s ht hi hk f hs hb hm
  obtain ⟨S,w,hS,hU,_,hw⟩ := compactstress hlr isOpen_Ioo hQ G (fun i => (hg i).1)
    (fun i => Set.Subset.trans (hg i).2 (prod_mono (Subset.refl _) hq)) hz
  obtain ⟨χ,hχ,hψ,hc,hx⟩ := time_cutoff ht hi
  obtain ⟨C,hC,h⟩ := profile_response_jets hS hU hQ hw hχ hψ k (Ioo 0 (2/3))
  obtain ⟨j,hj⟩ := exists_nat_gt C
  have hr : Retimes (Ioo 0 1) (Ioo 0 (2/3)) (s.time j) (s.h j) χ :=
    ⟨(s.length j).1.ne',fun _ h _ => hc h⟩
  refine hh j ((h _ _ (s.length j) hr (f j) ?_).increase (zero_le_one.trans hC) (by linarith))
  intro i
  apply Smooth.ext
  intro z
  change (f j i).val z = (χ.val z.1)^2 * (G i).val (slot (s.time j) (s.h j) z)
  by_cases hv : z.1 ∈ Ioo (0:ℝ) 1
  · rw [he j i z hv]
    by_cases hu : z.1 ∈ T
    · rw [hx _ hu,one_pow,one_mul]
    rw [image_eq_zero_of_notMem_tsupport (f := (f j i).val) (x := z) fun h => hu (hs j i h).1,
      mul_zero]
  have h₁ : z.1 ∉ tsupport χ.val := fun h => hv ⟨(hc h).1,by linarith [(hc h).2]⟩
  have h₂ : z ∉ tsupport (f j i).val := by
    intro h
    have hz := hi (hs j i h).1
    exact hv ⟨hz.1,by linarith [hz.2]⟩
  rw [image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂]
  norm_num

private theorem moment_scale (D : Domain 3) (f : Body) (c t : ℝ) (p : Point 3) :
    Rotation.moment D (fun i => c • f i) t p = c * Rotation.moment D f t p := by
  have he (x : Point 3) : assemble (fun i => c • f i) t x = c • assemble f t x := rfl
  simp only [Rotation.moment_apply,he,real_inner_smul_left,integral_const_mul]

theorem JetResponse.amplify {g f : Body} {I : Set ℝ} {Q : Set (Point 3)}
    {k : ℕ} {M σ : ℝ} (h : JetResponse D I Q k M g) (hσ : 0 < σ)
    (hy : ∀ i, f i = (σ^2) • g i) : JetResponse D I Q k (σ*M) f := by
  intro δ hδ
  obtain ⟨W,p,F,E,q,he⟩ := h δ hδ
  have hb (i) : Full k ((σ^2) • E i).val ((σ*M)^2*δ^2) := by
    rw [mul_pow σ M,mul_assoc (σ^2)]
    exact full_scale (he i) (regular (E i)) (sq_nonneg σ)
  exact ⟨_,_,_,_,q.amplify hσ.le hy,hb⟩

theorem normalized_profiles_jets (hlr : ∀ i, l i < r i)
    (hQ : region l r ⊆ D.carrier) (ht : IsCompact T) (hi : T ⊆ Ioo 0 (2/3))
    (hk : IsCompact K) (hq : K ⊆ region l r) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ {B : ℝ}, 0 < B → ∀ f : Body,
      (∀ i, Supported (T ×ˢ K) (f i)) → (∀ i, Full n (f i).val (B^2)) →
      (∀ t p, Rotation.moment D f t p = 0) →
      JetResponse D (Ioo 0 (2/3)) (region l r) k (M*B) f := by
  obtain ⟨n,ε,M,hε,hM,h⟩ := small_profiles_jets hlr hQ ht hi hk hq k
  let c := max 1 (Real.sqrt ε⁻¹)
  have hc : 1 ≤ c := le_max_left _ _
  have hc' := zero_lt_one.trans_le hc
  have he : ε⁻¹ ≤ c^2 := by
    rw [← Real.sq_sqrt (inv_nonneg.mpr hε.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
  refine ⟨n+k,Nat.le_add_left _ _,c*M,one_le_mul_of_one_le_of_one_le hc hM,?_⟩
  intro B hB f hs hb hm
  let σ := c*B
  have hσ : 0 < σ := mul_pos hc' hB
  let g := fun i => (σ^2)⁻¹ • f i
  have hg (i) : Supported (T ×ˢ K) (g i) :=
    (tsupport_smul_subset_right (fun _ => (σ^2)⁻¹) (f i).val).trans (hs i)
  have hle : (σ^2)⁻¹ * B^2 ≤ ε := by
    unfold σ
    rw [mul_pow,mul_inv, mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
    exact (inv_le_comm₀ (by positivity) hε).mpr he
  have hb' (i) : Full n (g i).val ε :=
    (full_scale ((hb i).lower (Nat.le_add_right _ _)) (regular _) (by positivity :
      0 ≤ (σ^2)⁻¹)).mono hle
  have hm' (t p) : Rotation.moment D g t p = 0 := by
    unfold g
    rw [moment_scale,hm,mul_zero]
  have hy (i) : f i = (σ^2) • g i := by
    unfold g
    rw [smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  rw [show c*M*B = σ*M by unfold σ; ring]
  exact (h g hg hb' hm').amplify hσ hy

theorem small_profiles (hlr : ∀ i, l i < r i)
    (hQ : region l r ⊆ D.carrier) (ht : IsCompact T) (hi : T ⊆ Ioo 0 (2/3))
    (hk : IsCompact K) (hq : K ⊆ region l r) (k : ℕ) :
    ∃ n : ℕ, ∃ ε M : ℝ, 0 < ε ∧ 1 ≤ M ∧ ∀ f : Body,
      (∀ i, Supported (T ×ˢ K) (f i)) → (∀ i, Full n (f i).val ε) →
      (∀ t p, Rotation.moment D f t p = 0) →
      Response D (Ioo 0 (2/3)) (region l r) k M f := by
  obtain ⟨n,ε,M,hε,hM,h⟩ := small_profiles_jets hlr hQ ht hi hk hq k
  exact ⟨n,ε,M,hε,hM,fun f hs hb hm => (h f hs hb hm).response⟩

theorem normalized_profiles (hlr : ∀ i, l i < r i)
    (hQ : region l r ⊆ D.carrier) (ht : IsCompact T) (hi : T ⊆ Ioo 0 (2/3))
    (hk : IsCompact K) (hq : K ⊆ region l r) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ {B : ℝ}, 0 < B → ∀ f : Body,
      (∀ i, Supported (T ×ˢ K) (f i)) → (∀ i, Full n (f i).val (B^2)) →
      (∀ t p, Rotation.moment D f t p = 0) →
      Response D (Ioo 0 (2/3)) (region l r) k (M*B) f := by
  obtain ⟨n,hn,M,hM,h⟩ := normalized_profiles_jets hlr hQ ht hi hk hq k
  exact ⟨n,hn,M,hM,fun hB f hs hb hm => (h hB f hs hb hm).response⟩

end NavierStokes.Three
