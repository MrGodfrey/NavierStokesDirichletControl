module

public import NavierStokes.BoundaryEntry.Drift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The quadratic part of the splice error -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain

variable {d : ℕ} {D : Domain d} {a b s t K L M R r : ℝ}
    {u v : D.Path} {P Q Z : Pair d}

theorem advect_self (hd : d = 2 ∨ d = 3) (U : D.vectorSobolev 2)
    {W : Point d → Point d} (hW : ContDiff ℝ ∞ W)
    (hU : ⇑(D.vectorSobolevEmbed 2 U) =ᵐ[D.bulk] W) :
    ⇑(advect D hd U (D.vectorSobolevJet 1 U)) =ᵐ[D.bulk] fun x => fderiv ℝ W x (W x) := by
  have hh := represents D (D.vectorSobolevJet 1 U) hW (by rw [D.vectorSobolevJet_apply];exact hU)
  filter_upwards [advect_ae D hd U (D.vectorSobolevJet 1 U),hU,
    ae_all_iff.mpr hh.2.2] with x hx he hg
  rw [hx,he]
  conv_rhs => rw [← sum_axis (W x),map_sum]
  simp only [map_smul,hg]

theorem Track.measurable (h : Track D a s u K r) :
    AEStronglyMeasurable u (timeMeasure a s) := by
  obtain ⟨U,hU,he⟩ := h.regular
  exact ((D.vectorSobolevEmbed 2).continuous.comp_aestronglyMeasurable
      hU.mem.aestronglyMeasurable).congr (he.mono fun _ ht => ht.1)

private theorem cost {E V H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : E →L[ℝ] V →L[ℝ] H) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b r : ℝ} {f : ℝ → E} {g : ℝ → V},
      TimeBound a b f r → AEStronglyMeasurable g (timeMeasure a b) → 0 ≤ K →
      (∀ᵐ t ∂timeMeasure a b, ‖g t‖ ≤ K) → TimeBound a b (fun t => A (f t) (g t)) (C*r) := by
  refine ⟨‖A‖ * |K|, by positivity, ?_⟩
  intro a b r f g hf hg hK hb
  rw [abs_of_nonneg hK,mul_right_comm]
  exact hf.bilinear A hg hK hb

theorem quadratic_bound (D : Domain d) (hd : d = 2 ∨ d = 3) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a s r : ℝ} {u : D.Path}, Track D a s u K r →
      ∃ f : D.Path, TimeBound a s f (C*r) ∧
      ∀ᵐ t ∂timeMeasure a s, ∀ W : Point d → Point d, ContDiff ℝ ∞ W →
        ⇑(u t) =ᵐ[D.bulk] W → ⇑(f t) =ᵐ[D.bulk] fun x => fderiv ℝ W x (W x) := by
  let A : D.vectorSobolev 2 →L[ℝ] D.gradientGraph (Point d) →L[ℝ] D.Velocity :=
    advect D hd
  obtain ⟨C,hC,hc⟩ := cost (E := D.vectorSobolev 2) (V := D.gradientGraph (Point d))
    (H := D.Velocity) A K
  refine ⟨C,hC,?_⟩
  intro a s r u h
  obtain ⟨U,hU,he⟩ := h.regular
  have hy := (D.vectorSobolevJet 1).continuous.comp_aestronglyMeasurable
    hU.mem.aestronglyMeasurable
  refine ⟨_,hc hU hy h.nonneg (he.mono fun _ ht => ht.2),?_⟩
  filter_upwards [he] with t ht W hW hw
  exact advect_self hd (U t) hW (by rw [ht.1];exact hw)

theorem derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {a s r : ℝ} {u : D.Path} {K : ℝ}, a < s → s-a ≤ 1 →
      Track D a s u K (r+r) → ‖u a‖ ≤ Real.sqrt (s-a)*r →
      TimeBound a s (deriv (weight a s) • u) (C*r) := by
  obtain ⟨C,hC,h⟩ := weight_bound
  refine ⟨C*3,by positivity,?_⟩
  intro a s r u K ha hs hu hz
  have hr : 0 ≤ r := by
    obtain ⟨_,hU,_⟩ := hu.regular
    linarith only [hU.nonneg]
  have hp := sub_pos.mpr ha
  let M := C/(s-a) * (Real.sqrt (s-a)*(3*r))
  have hm : 0 ≤ M := by unfold M; positivity
  have hc := (weight_smooth a s).continuous_deriv (by simp)
  have h' : TimeBound a s (deriv (weight a s) • u) (Real.sqrt (s-a)*M) := by
    refine TimeBound.pointwise ha.le hm (hc.aestronglyMeasurable.smul hu.measurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Pi.smul_apply',norm_smul]
    refine mul_le_mul (h ha hs _) ?_ (norm_nonneg _) (by positivity)
    linarith only [norm_sub_norm_le (u t) (u a),hu.modulus t (Ioo_subset_Icc_self ht),hz]
  refine h'.mono (le_of_eq ?_)
  unfold M
  calc
    _ = (Real.sqrt (s-a))^2 * (C/(s-a)) * (3*r) := by ring
    _ = _ := by rw [Real.sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne'];ring

end NavierStokes.Linear.Boundary.Entry
