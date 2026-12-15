module

public import NavierStokes.Three.Fixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pointwise slow jets of both scales, with only the two spatial powers lost by the heat operator. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

namespace Data

variable [Fintype ι] [Fintype J] {M : Exterior D Q ι} {T : D.TubeWidth} {α : ι → Smooth ℝ}
    {I : Set ℝ} {W : J → Wave D I Q 2} {C : ℝ} {n : ℕ}
    {f g E : Fin 3 → Smooth (SpaceTime 3)} {p F : Smooth (SpaceTime 3)}

variable (h : Data M T n B δ α W f g p F E) (hc : Fixed M T n C) (hb : 0 ≤ B) (hd : δ ∈ Ioc 0 1)

include h in
theorem part_inside (i : Index ι J) : Inside (I ×ˢ Q) (M.part α W i) := by
  rcases i with i|j
  · exact M.amplitude_inside α i (h.compact i.1) (h.support i.1)
  · exact (W j).input

include h in
theorem profile_compact (i : Index ι J) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ t ∉ K, M.profileField T α δ W i t = 0 := by
  rcases i with i|j
  · refine ⟨_,h.compact i.1,h.support i.1,fun t ht => ?_⟩
    rw [Exterior.profileField]
    simp only [image_eq_zero_of_notMem_tsupport ht,zero_smul]
  · exact (W j).compact_time

include h hc hb hd in
theorem profile_jet (hk : k ≤ n) (i : Index ι J) (t : ℝ) (x : Point 3) (hx : x ∈ closure D.carrier) :
    JetBound k (fun s => M.profileField T α δ W i s x) t (C*B) := by
  rcases i with i|j
  · exact (scale_jet ((h.slow i.1 t).lower hk) (M.base T δ i x)).mono
      (mul_le_mul_of_nonneg_right (hc.spatial _ hd i x hx) hb)
  · exact (((h.inner.wave j).velocity t x).lower hk).mono (le_mul_of_one_le_left hb hc.large)

include h hc hb hd in
theorem load_jet (hk : k+2 ≤ n) (i : Index ι J) (t : ℝ) (x : Point 3) :
    JetBound k (fun s => Smoothing.pulse 2 (scalarHeat (M.part α W i)) s x) t
      (4*C*B*δ⁻¹^2) := by
  have hC := hc.large
  have hδ := hd.1
  have h₁ : 1 ≤ δ⁻¹^2 := one_le_pow₀ ((one_le_inv₀ hδ).mpr hd.2)
  rcases i with i|j
  · have H := ((hc.input i (α := α) (h.slow i.1)).lower hk).heat
    refine pulse_jet_at ((H.time (scalarHeat _).regular t x).mono ?_)
    norm_num only [Nat.cast_ofNat]
    exact le_trans (by linarith : C*B + 3*(C*B) ≤ 4*C*B)
      (le_mul_of_one_le_right (by positivity) h₁)
  · exact pulse_jet_at ((((h.inner.wave j).heat t x).lower (show k ≤ n by omega)).mono
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb (by linarith : 1 ≤ 4*C))
        (sq_nonneg _)))

include h hc hb hd in
theorem fast_jet (hk : k ≤ n) (i : Index ι J) (t : ℝ) (x : Point 3) :
    JetBound k (fun s => Smoothing.pulse 2 (M.part α W i) s x) t (4*C*B*δ⁻¹^2) := by
  have hC := hc.large
  have hδ := hd.1
  have h₁ : 1 ≤ δ⁻¹^2 := one_le_pow₀ ((one_le_inv₀ hδ).mpr hd.2)
  have hl : C*B ≤ 4*C*B*δ⁻¹^2 :=
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ 4*C) hb).trans
      (le_mul_of_one_le_right (by positivity) h₁)
  rcases i with i|j
  · have H := (hc.input i (α := α) (h.slow i.1)).lower hk
    exact pulse_jet_at ((H.time (M.amplitude α i).regular t x).mono hl)
  · exact pulse_jet_at ((((h.inner.wave j).slow t x).lower hk).mono
      ((le_mul_of_one_le_left hb hc.large).trans hl))

end Data

end NavierStokes.Three
