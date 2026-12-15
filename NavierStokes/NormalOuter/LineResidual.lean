module

public import NavierStokes.NormalOuter.LineTone
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Antiperiodic residual of the entire linear inner field -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff

namespace NavierStokes.BoundaryDirection.Blocks

open Domain Linear NormalWave Layers NormalLine

variable {d : ℕ} {D : Domain d} {ι : Type} [Fintype ι]

theorem linear_residual (T : D.TubeWidth) (a : ι → Tone) (l : ℕ) (M : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ {J K U k B} {v : ι → Driver D J K} (X : Blocks T k M B U v),
      l+4 ≤ k → B ≤ 1 → ∀ δ ∈ Ioc (0:ℝ) 1, ∃ R : ℝ → SpaceTime d → Point d,
      ContDiff ℝ ∞ R.uncurry ∧ NormalOuter.Anti R ∧ (∀ θ, Quiet D J (R θ)) ∧
      (∀ θ t, ∀ x ∈ D.carrier, JetBound l (fun r => R θ (r,x)) t
        (C*B*(Real.sqrt δ)⁻¹*envelope D c δ x)) ∧
      ∀ t ∈ J, ∀ x ∈ D.carrier, NormalOuter.run δ R (t,x) =
        T.thermal (sectionAt (X.linear a δ)) t x + NormalOuter.mix U (X.linear a δ) (t,x) := by
  obtain ⟨L,hL,hl⟩ := frames T l (abs_nonneg M)
  obtain ⟨p,hp,hc,hm⟩ := ((rates_large 0).and (rates_pos.and
    (eventually_all.mpr fun i => seven (a i)))).exists
  refine ⟨p.1*Fintype.card ι*39*L*|M|,p.2,by positivity,hc,?_⟩
  intro J K U k B v X hk _ δ hd
  have hU : NormalOuter.BoundOn D J k U |M| :=
    fun t ht x hx => (X.bound t ht x hx).mono (le_abs_self _)
  have hb := X.nonneg
  have hn := zero_le_one.trans X.positive
  have hf {F} := hl X.compact X.smooth hU (mul_nonneg hn hb) hk (F := F)
  have hg (i) := one_tone (X.line i) (a i) X.smooth hf (hm i)
    (mul_nonneg hL (mul_nonneg hn hb)) hp hd
  have hs := Sheet.sum hp (fun i => (hg i).2)
  have hr := Realizes.sum (fun i => (hg i).1)
  refine ⟨∑ i, toneLoad (X.line i) (a i) δ,hs.smooth,hs.odd,hs.quiet,fun θ t x hx => ?_,
    fun t _ x hx => hr.eq t x hx⟩
  apply (hs.result hp hc (by positivity) hd.1 θ t hx).mono
  rw [abs_of_nonneg hn]
  exact le_of_eq (by ring)

end NavierStokes.BoundaryDirection.Blocks
