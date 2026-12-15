module

public import NavierStokes.Spaces.HighGrad
public import NavierStokes.Spaces.LocalDensity
public import NavierStokes.Spaces.ExtensionLine
import NavierStokes.Spaces.SobolevInequality
import Mathlib.Tactic.Positivity

/-!
# Iterating the inward-ray estimate

One integration per frame axis controls a value by integrals over the
fluid. Expand each derivative in the fixed Euclidean axes, retaining the
cutoff factors so that only local differentiation identities are needed.
-/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U : Set (Point d)}
  {F : List (Fin d) → Point d → ℝ}

/-- The differentiation identities hold in the interior of a single patch. -/
structure SmoothTower (D : Domain d) (U : Set (Point d))
    (F : List (Fin d) → Point d → ℝ) : Prop where
  smooth : ∀ l, ContDiff ℝ ∞ (F l)
  grad : ∀ l, ∀ x ∈ D.carrier ∩ U, ∀ i, fderiv ℝ (F l) x (axis i) = F (i :: l) x

theorem SmoothTower.sub {G : List (Fin d) → Point d → ℝ}
    (hF : D.SmoothTower U F) (hG : D.SmoothTower U G) :
    D.SmoothTower U (F-G) := by
  refine ⟨fun l => (hF.smooth l).sub (hG.smooth l),?_⟩
  intro l x hx i
  rw [Pi.sub_apply, fderiv_sub ((hF.smooth l).differentiable (by simp) x)
    ((hG.smooth l).differentiable (by simp) x),sub_apply,hF.grad l x hx,hG.grad l x hx]
  rfl

namespace HighGrid

def weight (D : Domain d) (F : List (Fin d) → Point d → ℝ) :
    ℕ → Cutoff d → List (Fin d) → Point d → ℝ≥0∞
  | 0, χ, l => D.carrier.indicator (fun y => ‖χ.val y • F l y‖ₑ)
  | n+1, χ, l => fun y => ∑ i,
      (weight D F n χ (i::l) y + weight D F n (χ.deriv i) l y)

theorem measurable_weight (hF : D.SmoothTower U F) (n : ℕ) (χ : Cutoff d)
    (l : List (Fin d)) : Measurable (weight D F n χ l) := by
  induction n generalizing χ l with
  | zero =>
    exact (χ.smooth.continuous.smul (hF.smooth l).continuous).eNorm.measurable.indicator
      D.isOpen.measurableSet
  | succ n ih =>
    rw [weight]
    exact Finset.measurable_fun_sum _ fun i _ => (ih _ _).add (ih _ _)

theorem step (hF : D.SmoothTower U F) (χ : Cutoff d) (hs : tsupport χ.val ⊆ U)
    (l : List (Fin d)) (y : Point d) :
    D.carrier.indicator (fun x => ‖fderiv ℝ (fun z => χ.val z • F l z) x‖ₑ) y ≤
      weight D F 1 χ l y := by
  by_cases hy : y ∈ D.carrier
  · rw [indicator_of_mem hy, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (opNorm_le_sum_axis _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _),weight]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [weight,weight,indicator_of_mem hy,indicator_of_mem hy,ofReal_norm,
      fderiv_fun_smul (χ.smooth.differentiable (by simp) y)
      ((hF.smooth l).differentiable (by simp) y),add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply]
    by_cases h : y ∈ tsupport χ.val
    · rw [hF.grad l y ⟨hy,hs h⟩]
      exact eNorm_add_le _ _
    · simp [image_eq_zero_of_notMem_tsupport h,Cutoff.deriv]
  · rw [indicator_of_notMem hy]
    exact bot_le

theorem marginal (R : Point d ≃ₗᵢ[ℝ] Point d)
    (hR : ∀ y ∈ D.carrier ∩ U, ∀ z ∈ U, ∀ (i : Fin d) (t : ℝ),
      0 ≤ t → y-z = t • R (axis i) → z ∈ D.carrier)
    (hF : D.SmoothTower U F) (s : Finset (Fin d)) (χ : Cutoff d) (hs : tsupport χ.val ⊆ U)
    (l : List (Fin d)) (x : Fin d → ℝ) :
    weight D F 0 χ l (frame R x) ≤
      lmarginal (fun _ => volume) s (weight D F s.card χ l ∘ frame R) x := by
  induction s using Finset.induction_on generalizing χ l x with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,lmarginal_insert _
      ((measurable_weight hF _ χ l).comp (frame R).continuous.measurable) hi x]
    refine (grid_line R hR ((χ.smooth.smul (hF.smooth l)).of_le (by simp))
      χ.compact.smul_right ((tsupport_smul_subset_left _ _).trans hs) x i).trans ?_
    apply lintegral_mono
    intro t
    refine (step hF χ hs l _).trans ?_
    let z := update x i t
    let W := fun (φ : Cutoff d) (m : List (Fin d)) =>
      weight D F s.card φ m ∘ frame R ∘ updateFinset z s
    have hm (φ : Cutoff d) (m : List (Fin d)) : Measurable (W φ m) :=
      (measurable_weight hF _ φ m).comp
        ((frame R).continuous.measurable.comp measurable_updateFinset)
    rw [weight]
    unfold lmarginal
    change _ ≤ ∫⁻ y, ∑ j, (W χ (j::l) y + W (χ.deriv j) l y) ∂Measure.pi (fun _ : s => volume)
    rw [lintegral_finsetSum _ (f := fun j y => W χ (j::l) y + W (χ.deriv j) l y) (fun j _ => (hm χ (j::l)).add (hm (χ.deriv j) l))]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [lintegral_add_left (hm χ (j::l))]
    exact add_le_add (ih χ hs (j::l) z) (ih (χ.deriv j)
      ((tsupport_fderiv_apply_subset ℝ _).trans hs) l z)

end HighGrid

end NavierStokes.Domain
