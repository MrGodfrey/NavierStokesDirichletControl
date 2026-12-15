module

public import NavierStokes.NormalOuter.Heat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The remaining terms linear in the oscillating amplitudes -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

def linear (δ : ℝ) (U : SpaceTime d → Point d) (L H : ℝ → SpaceTime d → Point d)
    (θ : ℝ) := (δ * Real.sqrt δ) • (slow (H θ) + mix U (H θ) + mix U (L θ))

def linearCost (d k : ℕ) (M : ℝ) :=
  M + d*M + mixCost k M*M + mixCost k M*M

theorem linearCost_nonneg (d k : ℕ) (hM : 0 ≤ M) : 0 ≤ linearCost d k M := by
  unfold linearCost mixCost
  positivity

namespace Data

variable (h : Data D J k M B U A L W H πA πL πW q)
include h

theorem linear_smooth (δ : ℝ) : ContDiff ℝ ∞ (NormalOuter.linear δ U L H).uncurry :=
  (((phaseSlow_smooth h.correction.smooth).add
    (phaseMix_smooth h.smooth h.correction.smooth)).add
    (phaseMix_smooth h.smooth h.linear.smooth)).const_smul (δ * Real.sqrt δ)

theorem linear_off (δ θ : ℝ) : Quiet D J (NormalOuter.linear δ U L H θ) := by
  have hs := slice_smooth h.correction.smooth θ
  intro t ht x hx
  simp only [NormalOuter.linear,Pi.smul_apply,Pi.add_apply,
    slow_off h.compact hs (h.correction.off θ) t ht x hx,
    mix_off h.compact h.smooth hs (h.correction.off θ) t ht x hx,
    mix_off h.compact h.smooth (slice_smooth h.linear.smooth θ) (h.linear.off θ) t ht x hx,
    add_zero,smul_zero]

theorem linear_anti (δ : ℝ) : Anti (NormalOuter.linear δ U L H) := by
  intro θ
  rw [NormalOuter.linear,h.correction.anti θ,h.oddL θ,← neg_one_smul ℝ (H θ),
    ← neg_one_smul ℝ (L θ),slow_smul,mix_smul (slice_smooth h.correction.smooth θ),
    mix_smul (slice_smooth h.linear.smooth θ),NormalOuter.linear,← smul_add,← smul_add,
    neg_one_smul,smul_neg]

theorem linear_bound (hM : 0 ≤ M) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (θ : ℝ) :
    OnClosure D k (NormalOuter.linear δ U L H θ) (linearCost d k M * B * (δ*Real.sqrt δ)) := by
  have hg := slice_smooth h.correction.smooth θ
  have hf := slice_smooth h.linear.smooth θ
  have hb : BoundOn D J (k+1) U M :=
    fun t ht x hx => (h.bound _ ht _ hx).lower (Nat.le_succ _)
  have h₁ := mix_bound h.compact h.smooth hg (h.correction.off θ) hb
    (h.correction.toProfile.lower (Nat.le_succ _)|>.bound θ) hM (mul_nonneg hM hB)
  have h₂ := mix_bound h.compact h.smooth hf (h.linear.off θ) hb
    (h.linear.toProfile.lower (Nat.le_succ _)|>.bound θ) hM (mul_nonneg hM hB)
  intro z hz
  have hs := (slow_smooth hg).add (mix_smooth h.smooth hg)
  have he := ((slow_jet hg (h.correction.bound θ z hz)).add (h₁ z hz)
    (slow_smooth hg).contDiffAt (mix_smooth h.smooth hg).contDiffAt).add
      (h₂ z hz) hs.contDiffAt (mix_smooth h.smooth hf).contDiffAt
  apply (jet_scale (hs.add (mix_smooth h.smooth hf)).contDiffAt he (δ*Real.sqrt δ)).mono
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ δ*Real.sqrt δ)]
  unfold linearCost
  exact le_of_eq (by ring)

end Data

end NavierStokes.NormalOuter
