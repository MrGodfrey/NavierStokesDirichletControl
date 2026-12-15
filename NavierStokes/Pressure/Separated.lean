module

public import NavierStokes.Pressure.SeparatedGraph
public import NavierStokes.Energy.ReturnCoercive
import Mathlib.Tactic.Ring

/-!
# Separated tests of the distributional momentum equation

A smooth compact solenoidal velocity determines a spacetime test for every
smooth time cutoff. The distributional pressure drops out on this test.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {a b : ℝ} {u : D.Path} {v : ℝ → D.VGraph}

theorem exists_separated (w : D.VGraph) (hw : D.VEmbed w ∈ D.smoothSolenoidal)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ioo a b) :
    ∃ (X : Fin d → D.Test a b) (hx : divTest X = 0),
      testPath X hx = fun t => χ t • w := by
  obtain ⟨Y,hY,hcY,hsY,heY,hdY⟩ := hw
  let Z := fun (i : Fin d) (z : SpaceTime d) => χ z.1 * Y z.2 i
  have hsZ (i : Fin d) : tsupport (Z i) ⊆ tsupport χ ×ˢ tsupport Y := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    refine ⟨subset_closure ?_, subset_closure ?_⟩
    · exact fun h => hz (by simp [Z,h])
    · exact fun h => hz (by simp [Z,h])
  let X : Fin d → D.Test a b := fun i =>
    ⟨Z i, (hχ.comp contDiff_fst).mul ((contDiff_euclidean.mp hY i).comp contDiff_snd),
     (hc.isCompact.prod hcY.isCompact).of_isClosed_subset (isClosed_tsupport _) (hsZ i),
     (hsZ i).trans (prod_mono hs hsY)⟩
  have hx : divTest X = 0 := by
    apply TestFunction.ext
    rintro ⟨t,x⟩
    have h (i : Fin d) : Domain.dx i (X i) (t,x) =
        χ t * fderiv ℝ (fun y => Y y i) x (axis i) := by
      rw [← testField_spatial]
      change fderiv ℝ (χ t • (fun y => Y y i)) x (axis i) = _
      rw [fderiv_const_smul ((contDiff_euclidean.mp hY i).differentiable (by simp) x) (χ t)]
      rfl
    simp only [divTest_apply, h, ← Finset.mul_sum, hdY, mul_zero]
    rfl
  refine ⟨X,hx,?_⟩
  funext t
  apply D.VEmbed_injective
  rw [testPath_value, map_smul]
  apply Lp.ext
  refine (testVelocity_ae X t).trans ?_
  filter_upwards [Lp.coeFn_smul (χ t) (D.VEmbed w), heY] with x he hy
  rw [he, Pi.smul_apply, hy]
  rfl

theorem separated_action (hd : d = 2 ∨ d = 3) (w : D.VGraph)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (X : Fin d → D.Test a b) (hx : divTest X = 0)
    (hX : testPath X hx = fun t => χ t • w)
    (t : ℝ) (z : D.VGraph) (hz : D.VEmbed z = u t) :
    action u 0 X t = -deriv χ t * ⟪u t, D.VEmbed w⟫ + χ t * D.testedRate hd w z := by
  have hder : deriv (testPath X hx) t = deriv χ t • w := by
    rw [hX]
    exact ((hχ.differentiable (by simp) t).hasDerivAt.smul_const w).deriv
  have ht : ⟪D.VEmbed (deriv (testPath X hx) t), D.VEmbed z⟫ =
      deriv χ t * ⟪u t, D.VEmbed w⟫ := by
    rw [hder, map_smul D.VEmbed (deriv χ t) w,
      real_inner_smul_left, real_inner_comm (D.VEmbed z) (D.VEmbed w), hz]
  have hv : (χ t • w).val.snd = χ t • w.val.snd := rfl
  rw [testPath_action hd continuous_zero X hx t z hz, ht, hX]
  simp only [hv, real_inner_smul_left,
    map_smul, smul_eq_mul, Pi.zero_apply, inner_zero_left, integral_zero, sub_zero,
    Domain.testedRate]
  ring

theorem separated_zero (hd : d = 2 ∨ d = 3) (w : D.VGraph)
    (hw : D.VEmbed w ∈ D.smoothSolenoidal) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioo a b)
    (hu : MemLp u 2 (timeMeasure a b)) (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t)
    (hp : ∃ p : D.Pressure a b, Domain.Momentum u 0 p) :
    (∫ t, -deriv χ t * ⟪u t,D.VEmbed w⟫ + χ t * D.testedRate hd w (v t)
      ∂timeMeasure a b) = 0 := by
  obtain ⟨X,hx,hX⟩ := exists_separated w hw χ hχ hc hs
  have h := (evolution_iff hu continuous_zero).mp hp X hx
  rw [← action_integral] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [he] with t ht
  exact (separated_action hd w χ hχ X hx hX t (v t) ht).symm

end
end NavierStokes.Pressure
