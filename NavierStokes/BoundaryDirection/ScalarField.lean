module

public import NavierStokes.BoundaryDirection.WaveData
public import NavierStokes.BoundaryDirection.InnerRegular
public import NavierStokes.BoundaryDirection.InnerBound
public import NavierStokes.NormalOuter.Velocity
public import NavierStokes.NormalOuter.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong bounds and constraints for the entire oscillatory field

Combine the regular harmonic response and the fast collar correction with the same constant for the field, its spatial jets and its time derivative.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear NormalWave NormalOuter

namespace Blocks

variable {D : Domain d} {T : D.TubeWidth} {J I : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B M δ : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K}

set_option maxHeartbeats 700000 in
theorem field_bound (T : D.TubeWidth) (a : ι → Tone) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {K : Set (Point d)} {k : ℕ} {B : ℝ}
      {U : SpaceTime d → Point d} {v : ι → Driver D J K} (X : Blocks T k M B U v),
      3 ≤ k → B ≤ 1 → ∀ δ ∈ Ioc (0:ℝ) 1,
        ContDiff ℝ ∞ (X.field a δ) ∧ Quiet D J (X.field a δ) ∧
        (∀ t, ∀ x ∈ D.carrier, Piola.div (sectionAt (X.field a δ) t) x = 0) ∧
        ∀ t, ∀ x ∈ D.carrier,
          ‖X.field a δ (t,x)‖ ≤ C*B*(Real.sqrt δ)⁻¹ ∧
          JetBound 2 (sectionAt (X.field a δ) t) x (C*B*(Real.sqrt δ)⁻¹*δ⁻¹^2) ∧
          ‖deriv (fun r => X.field a δ (r,x)) t‖ ≤ C*B*(Real.sqrt δ)⁻¹*δ⁻¹^2 := by
  obtain ⟨C,c,hC,hc,h⟩ := inner_bound T a M
  let L := outerBound a M
  refine ⟨8*max L 0+C,by positivity,?_⟩
  intro J K k B U v X hk hB δ hδ
  have hM : 0 ≤ L := (zero_le_one.trans X.positive).trans (outerBound_ge a M)
  have hb : B ∈ Icc 0 1 := ⟨X.nonneg,hB⟩
  have hd := hδ.1
  have hn := X.nonneg
  rw [max_eq_left hM]
  obtain ⟨H,h₁,h₂,h₃,h₄⟩ := X.outer_data a (l:=1) hk hB hδ
  obtain ⟨hi,ho,hv⟩ := X.inner_regular a hd
  have hu : InnerRegular D J (X.outer a δ) :=
    ⟨H.velocity_smooth δ,H.velocity_off δ,fun t _ hx => H.velocity_div δ t hx⟩
  have hf : InnerRegular D J (X.field a δ) := hu.add ⟨hi,ho,hv⟩
  refine ⟨hf.smooth,hf.quiet,hf.div,?_⟩
  intro t x hx
  have he : Layers.envelope D c δ x ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) Metric.infDist_nonneg) hd.le)
  have hs := H.velocity_space hM hb hδ t (subset_closure hx)
  have ht := H.velocity_rate hM hb hδ h₁ h₂ h₃ h₄ t (subset_closure hx)
  obtain ⟨hi₀,_,hi₂,hi₃⟩ := h X hk hB δ hδ t x hx
  let R := 8*L*B*(Real.sqrt δ)⁻¹
  have hr : 4*L*B*(Real.sqrt δ)⁻¹ ≤ R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hM) hn) (by positivity)
  refine ⟨(norm_add_le _ _).trans ((add_le_add (hs.base.trans hr)
    (hi₀.trans (mul_le_of_le_one_right (by positivity) he))).trans (le_of_eq ?_)),?_,?_⟩
  · unfold R
    ring
  · have hr' : R ≤ R*δ⁻¹^2 := le_mul_of_one_le_right (by unfold R; positivity)
      (one_le_pow₀ ((one_le_inv₀ hd).mpr hδ.2))
    have hq : JetBound 2 (sectionAt (X.outer a δ) t) x (R*δ⁻¹^2) :=
      (hs.lower (by decide)).mono (hr.trans hr')
    exact (hq.add hi₂ (section_smooth hu.smooth t).contDiffAt
      (section_smooth hi t).contDiffAt).mono (le_of_eq (by unfold R;ring))
  have hw (V : SpaceTime d → Point d) (hV : ContDiff ℝ ∞ V) :
      DifferentiableAt ℝ (fun r => V (r,x)) t :=
    (hV.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
  have ht' := ((hw _ hu.smooth).hasDerivAt.add (hw _ hi).hasDerivAt).deriv
  change ‖deriv ((fun r => X.outer a δ (r,x)) + fun r => X.innerLayer a δ (r,x)) t‖ ≤ _
  rw [ht',inv_pow]
  refine (norm_add_le _ _).trans ((add_le_add ht hi₃).trans (le_of_eq ?_))
  rw [inv_pow]
  unfold L
  ring

end Blocks

end NavierStokes.BoundaryDirection
