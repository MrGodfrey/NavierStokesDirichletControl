module

public import NavierStokes.Spaces.RellichFour
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The convective form as a bounded trilinear map

Pair each weak derivative of the middle input with an L² product of the
two L⁴ fields. This construction also accepts fields with nonzero trace.
-/

@[expose] public section

open MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

instance four_four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_ofNat 2, ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
  norm_num

abbrev VelocityFour := Lp (Point d) 4 D.bulk

def coordinateFlux (i : Fin d) : Point d →L[ℝ] Point d →L[ℝ] Point d :=
  (lsmul ℝ ℝ).comp (EuclideanSpace.proj i)

theorem coordinateFlux_norm_le (i : Fin d) : ‖coordinateFlux i‖ ≤ 1 := by
  refine (coordinateFlux i).opNorm_le_bound₂ zero_le_one fun u w => ?_
  change ‖u i • w‖ ≤ _
  rw [norm_smul, one_mul]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le u i) (norm_nonneg _)

def flux (i : Fin d) : D.VelocityFour →L[ℝ] D.VelocityFour →L[ℝ] D.Velocity :=
  (coordinateFlux i).holderL D.bulk 4 4 2

theorem flux_ae (i : Fin d) (u w : D.VelocityFour) :
    ⇑(D.flux i u w) =ᵐ[D.bulk] (fun x => u x i • w x) :=
  (coordinateFlux i).coeFn_holder (r := 2) u w

theorem flux_le (i : Fin d) (u w : D.VelocityFour) :
    ‖D.flux i u w‖ ≤ ‖u‖ * ‖w‖ := by
  refine ((coordinateFlux i).norm_holder_apply_apply_le (r := 2) u w).trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coordinateFlux_norm_le i) (norm_nonneg u)) (norm_nonneg w)

def mixedTerm (i : Fin d) :
    D.VelocityFour →L[ℝ] D.Derivs (Point d) →L[ℝ] D.VelocityFour →L[ℝ] ℝ :=
  (compL ℝ D.VelocityFour D.Velocity ℝ).flip.bilinearComp (D.flux i)
    ((innerSL ℝ : D.Velocity →L[ℝ] D.Velocity →L[ℝ] ℝ).comp
      (PiLp.proj 2 (fun _ : Fin d => D.Velocity) i))

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem normedContinuousAdd (Z : Type*) [NormedAddCommGroup Z] : ContinuousAdd Z := inferInstance

local instance : ContinuousAdd (Y →L[ℝ] X →L[ℝ] ℝ) := normedContinuousAdd (Y →L[ℝ] X →L[ℝ] ℝ)

def sumForms (b : Fin d → X →L[ℝ] Y →L[ℝ] X →L[ℝ] ℝ) :
    X →L[ℝ] Y →L[ℝ] X →L[ℝ] ℝ :=
  ∑ i, b i

theorem sumForms_apply (b : Fin d → X →L[ℝ] Y →L[ℝ] X →L[ℝ] ℝ) (x : X) (y : Y) (z : X) :
    sumForms b x y z = ∑ i, b i x y z := by
  simp only [sumForms, _root_.sum_apply]

end

/-- The middle argument is the tuple of directional derivatives. -/
def mixedTrilinear :
    D.VelocityFour →L[ℝ] D.Derivs (Point d) →L[ℝ] D.VelocityFour →L[ℝ] ℝ :=
  sumForms D.mixedTerm

theorem mixedTrilinear_inner (u : D.VelocityFour) (g : D.Derivs (Point d)) (w : D.VelocityFour) :
    D.mixedTrilinear u g w = ∑ i, ⟪g i, D.flux i u w⟫ := by
  rw [mixedTrilinear, sumForms_apply]
  rfl

theorem mixedTrilinear_le (u : D.VelocityFour) (g : D.Derivs (Point d)) (w : D.VelocityFour) :
    |D.mixedTrilinear u g w| ≤ (d : ℝ) * ‖u‖ * ‖g‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs, D.mixedTrilinear_inner]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i _ => (norm_inner_le_norm (𝕜 := ℝ) (g i) (D.flux i u w)).trans
      (mul_le_mul (PiLp.norm_apply_le g i) (D.flux_le i u w) (norm_nonneg _) (norm_nonneg _)))).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Pull back the mixed form along the physical embedding and the
gradient projection. -/
def trilinear (hd : d = 2 ∨ d = 3) :
    D.VGraph →L[ℝ] D.VGraph →L[ℝ] D.VGraph →L[ℝ] ℝ :=
  ((D.VEmbedFour hd).precomp (σ := RingHom.id ℝ) (τ := RingHom.id ℝ) ℝ).postcomp
    (σ := RingHom.id ℝ) D.VGraph ∘L
    D.mixedTrilinear.bilinearComp (D.VEmbedFour hd)
      ((WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))).comp D.VGraph.subtypeL)

variable (hd : d = 2 ∨ d = 3)

theorem trilinear_eq_mixed (u v w : D.VGraph) :
    D.trilinear hd u v w =
      D.mixedTrilinear (D.VEmbedFour hd u) v.val.snd (D.VEmbedFour hd w) :=
  rfl

theorem trilinear_le (u v w : D.VGraph) :
    |D.trilinear hd u v w| ≤ (d : ℝ) * ‖D.VEmbedFour hd u‖ * ‖v.val.snd‖ * ‖D.VEmbedFour hd w‖ :=
  D.mixedTrilinear_le _ _ _

/-- Integrability follows by pairing two L² fields. -/
theorem convection_integrable (i : Fin d) (u : D.VelocityFour) (g : D.Velocity)
    (w : D.VelocityFour) :
    Integrable (fun x => u x i * ⟪g x, w x⟫) D.bulk := by
  refine (L2.integrable_inner (𝕜 := ℝ) g (D.flux i u w)).congr ?_
  filter_upwards [D.flux_ae i u w] with x hx
  rw [hx, inner_smul_right]

theorem mixedTrilinear_apply (u : D.VelocityFour) (g : D.Derivs (Point d))
    (w : D.VelocityFour) :
    D.mixedTrilinear u g w = ∑ i, ∫ x, u x i * ⟪g i x, w x⟫ ∂D.bulk := by
  rw [D.mixedTrilinear_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.flux_ae i u w] with x hx
  rw [hx, inner_smul_right]

theorem trilinear_apply (u v w : D.VGraph) :
    D.trilinear hd u v w =
      ∑ i, ∫ x, D.VEmbed u x i * ⟪v.val.snd i x, D.VEmbed w x⟫ ∂D.bulk := by
  rw [D.trilinear_eq_mixed, D.mixedTrilinear_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply integral_congr_ae
  filter_upwards [D.VEmbedFour_ae hd u, D.VEmbedFour_ae hd w] with x hu hw
  rw [hu, hw]

end NavierStokes.Domain
