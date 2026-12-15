module

public import NavierStokes.NormalOuter.Rapid
public import NavierStokes.BoundaryDirection.WaveData
public import NavierStokes.BoundaryDirection.InnerBound
public import NavierStokes.BoundaryDirection.InnerRegular
import Mathlib.Tactic.Positivity

/-! # Rapid bounds for the actual finite sum of normal control blocks -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace NavierStokes.BoundaryDirection.Blocks

open Linear NormalWave Remainder Real

variable {d : ℕ} {D : Domain d} {M C κ : ℝ} {U : SpaceTime d → Point d}
  {ι : Type} [Fintype ι]

theorem rapid (T : D.TubeWidth) (a : ι → Tone) (s t : ℝ)
    (hu : ContDiff ℝ ∞ U) (hM : 0 ≤ M) (hC : 0 ≤ C) (hκ : 0 < κ) :
    ∃ M' ρ : ℝ, 0 ≤ M' ∧ 0 < ρ ∧
    (∀ r ∈ Icc s t, ∀ x ∈ D.carrier, ‖U (r,x)‖ ≤ M' ∧
      D.wallDist x * ‖fderiv ℝ (sectionAt U r) x‖ ≤ M') ∧
    ∀ {J K k B} {v : ι → Driver D J K} (X : Blocks T k M B U v), 3 ≤ k → B ≤ 1 →
      ∀ δ ∈ Ioc (0:ℝ) ρ, ∀ {R : SpaceTime d → Point d} (hR : Continuous R),
      (∀ r ∈ Icc s t, lpNorm (sectionAt R r) 2 D.bulk ≤ C*(√δ)⁻¹) →
      (∀ r ∈ Icc s t, lpNorm (fun x => D.wallDist x • R (r,x)) 2 D.bulk ≤ C*√δ) →
      Rapid D (sectionAt (U + X.field a δ)) hR s t (√δ) M' κ := by
  obtain ⟨L,c,hL,hc,hl⟩ := inner_bound T a M
  obtain ⟨M',ρ,hm,hρ,htail,h⟩ := NormalOuter.rapid D s t hu
    (hM.trans (outerBound_ge a M)) (hC.trans (le_max_left C L)) hc hκ
  refine ⟨M',min ρ 1,hm,by positivity,htail,?_⟩
  intro J K k B v X hk hb δ hd R hR hr hw
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨hd.1,hd.2.trans (min_le_right ..)⟩
  have he := (X.outer_data a (l := 0) (by omega) hb hδ).1
  rw [field,← add_assoc]
  refine h he ⟨X.nonneg,hb⟩ ⟨hd.1,hd.2.trans (min_le_left ..)⟩ (X.inner_regular a hd.1).1
    (fun r _ x hx => ?_) hR (fun r hrt => (hr r hrt).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))) (fun r hrt =>
      (hw r hrt).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  obtain ⟨hv,hg,_⟩ := hl X hk hb δ hδ r x hx
  have ha := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hL hb).trans
    (le_max_right C L)) (by positivity : 0 ≤ (√δ)⁻¹)
  exact ⟨hv.trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le),
    hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha
      (inv_nonneg.mpr hd.1.le)) (Real.exp_pos _).le)⟩

end NavierStokes.BoundaryDirection.Blocks
