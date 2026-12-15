module

public import NavierStokes.Three.WallOuter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compact internal oscillations and the wall stress for physical profiles -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Distributions

namespace NavierStokes.Three

open Domain Domain.TubeWidth Linear Linear.Smoothing Stress Stress.Line Stress.Osc

variable {D : Domain 3} {Q : Set (Point 3)} {T : D.TubeWidth}
  {ι J : Type} {I : Set ℝ} {k : ℕ} {B C κ δ : ℝ}

theorem signal_size [Fintype J] (T : D.TubeWidth) (l : J → ℕ)
    (hQ : closure Q ⊆ D.carrier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ} {k : ℕ} {B δ : ℝ} {W : J → Wave D I Q 2},
      0 ≤ B → 0 ≤ δ → (∀ j, CompactBounds k B δ (W j)) →
      ∀ t, OuterSize T δ (C*B) (signal l W (δ^4) t) := by
  have hc : IsCompact (closure Q) :=
    D.compact_closure.of_isClosed_subset isClosed_closure (hQ.trans subset_closure)
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn
    (D.continuous_wallDist.continuousOn.inv₀ fun _ hx => (wallDist_pos (hQ hx)).ne')
  let M := max 1 K
  have hM : 1 ≤ M := le_max_left ..
  have hm := zero_le_one.trans hM
  refine ⟨M * (Fintype.card J : ℝ),by positivity,?_⟩
  intro I k B δ W hB hδ hW t
  have h (x) : ‖signal l W (δ^4) t x‖ ≤ (Fintype.card J : ℝ) * B := by
    unfold signal mainWave Layers.cosineSum
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      ((hW j).velocity t x).base
  constructor
  · intro x _
    rw [mul_assoc]
    exact (h x).trans (le_mul_of_one_le_left (by positivity) hM)
  intro x hx
  have hdep := (T.depth_pos (T.core_subset hx.2) hx.1).le
  by_cases hq : x ∈ Q
  · have hr := wallDist_pos hx.1
    have hi : (D.wallDist x)⁻¹ ≤ M :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hK x (subset_closure hq)).trans (le_max_right ..))
    have hd : 1 ≤ M * (δ + T.depth x) := by
      apply ((inv_le_iff_one_le_mul₀ hr).mp hi).trans
      exact mul_le_mul_of_nonneg_left ((T.infDist_le_depth (T.core_subset hx.2) hx.1).trans
        (le_add_of_nonneg_left hδ)) hm
    apply (abs_real_inner_le_norm _ _).trans
    rw [T.inward_norm (T.core_subset hx.2),one_mul]
    apply (h x).trans
    exact (le_mul_of_one_le_left (by positivity) hd).trans_eq (by ring)
  have hz : signal l W (δ^4) t x = 0 := by
    unfold signal mainWave Layers.cosineSum
    refine Finset.sum_eq_zero fun j _ => ?_
    have ht : (t,x) ∉ tsupport (W j).A.uncurry :=
      fun he => hq ((hW j).spatial he).2
    have hh := image_eq_zero_of_notMem_tsupport ht
    change (W j).A t x = 0 at hh
    simp only [hh,smul_zero]
  rw [hz,inner_zero_right,abs_zero]
  positivity

variable [Fintype ι] [Fintype J]

theorem data_layer_tests (G : Background 3) (M : Exterior D Q ι) (T : D.TubeWidth)
    (l : J → ℕ) (s t : ℝ) (hQ : closure Q ⊆ D.carrier)
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h B δ : ℝ}, s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 →
    0 ≤ B → δ ∈ Ioc 0 1 → ∀ {I : Set ℝ} {α : ι → Smooth ℝ} {W : J → Wave D I Q 2}
      {f g : Fin 3 → Smooth (SpaceTime 3)} {p F : Smooth (SpaceTime 3)}
      {E : Fin 3 → Smooth (SpaceTime 3)}, Data M T 3 B δ α W f g p F E →
    ∀ {U Z : D.Path} {V : ℝ → Point 3 → Point 3},
    ContDiff ℝ ∞ V.uncurry →
    (∀ τ ∈ Ioo a (a+3*h/4), LayerSize T κ δ (L*B) (V τ)) →
    (∀ τ ∈ Ioo a (a+3*h/4), ⇑(U τ) =ᵐ[D.bulk] M.outer T α δ τ + signal l W (δ^4) τ) →
    (∀ τ ∈ Ioo a (a+3*h/4), ⇑(Z τ) =ᵐ[D.bulk] M.outer T α δ τ + signal l W (δ^4) τ + V τ) →
    LayerTests D G a h U Z (C * (h/8)⁻¹^N * (B^2*δ^2)) := by
  obtain ⟨C,hC,N,hN⟩ := layer_tests G T s t hκ
  obtain ⟨R,hR,hr⟩ := M.outer_bound T
  obtain ⟨P,hP,hp⟩ := signal_size T l hQ
  let K := R+P+L
  refine ⟨max 1 (C*K^2),le_max_left ..,N,?_⟩
  intro a h B δ ha hb hh hB hδ I α W f g p F E H U Z V hV hv hU hZ y v j hy hj
  let u := fun τ => M.outer T α δ τ + signal l W (δ^4) τ
  have hu : ContinuousOn u.uncurry (Ioo a (a+3*h/4) ×ˢ D.carrier) :=
    (M.outer_cont T α δ _).add (signal_regular l W (δ^4)).continuous.continuousOn
  have ho (τ) : OuterSize T δ (K*B) (u τ) := by
    have he := hr hδ (α := α) τ fun i => (H.slow i τ).base
    apply (he.add (hp hB hδ.1.le H.inner.wave τ)).mono hδ.1.le
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hB
  have hk : 0 ≤ K := by unfold K; positivity
  have hd : L*B ≤ K*B := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_nonneg hR hP)) hB
  have hz := hN ha hb hh (mul_nonneg hk hB) hδ.1 hu hV.continuous.continuousOn
    (fun τ _ => ho τ) (fun τ ht => (hv τ ht).mono hδ.1.le hd) hU hZ y v j hy hj
  have h₀ := hh.1
  apply hz.mono
  calc
    _ = (C*K^2) * (h/8)⁻¹^N * (B^2*δ^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
      (by positivity)) (by positivity)

end NavierStokes.Three
