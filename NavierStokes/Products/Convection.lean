module

public import NavierStokes.Products.Gradient

/-!
# Continuous bilinear advection with one spatial derivative lost

The pointwise vector product is first formed in L², then lifted into
the Sobolev graph. The inputs may have arbitrary traces.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3) (k : ℕ)

include hd in
theorem exists_highFlux (j : Fin d) :
    ∃ F : D.vectorSobolev (k+2) →L[ℝ] D.vectorSobolev (k+1) →L[ℝ] D.vectorSobolev (k+1),
    ∀ u v, ∀ᵐ x ∂D.bulk, D.vectorSobolevEmbed (k+1) (F u v) x =
      D.vectorSobolevEmbed (k+2) u x j • D.vectorSobolevEmbed (k+1) v x := by
  let L := (D.flux j).bilinearComp (D.vectorSobolevFour (k+1) hd) (D.vectorSobolevFour k hd)
  have he (u v) : ∀ᵐ x ∂D.bulk, L u v x =
      D.vectorSobolevEmbed (k+2) u x j • D.vectorSobolevEmbed (k+1) v x := by
    filter_upwards [D.flux_ae j (D.vectorSobolevFour (k+1) hd u) (D.vectorSobolevFour k hd v),
      D.vectorSobolevFour_ae (k+1) hd u,D.vectorSobolevFour_ae k hd v] with x hx hu hv
    rw [hu,hv] at hx
    exact hx
  have h (u v) : ∃ z, D.vectorSobolevEmbed (k+1) z = L u v := by
    apply (D.vectorSobolev_range _ _).mpr
    intro i
    apply Reg.product hd (D.vectorSobolev_reg (k+2) u j) (D.vectorSobolev_reg (k+1) v i)
    filter_upwards [he u v,D.componentBulk_ae i (L u v),
      D.componentBulk_ae j (D.vectorSobolevEmbed (k+2) u),
      D.componentBulk_ae i (D.vectorSobolevEmbed (k+1) v)] with x hx hz hu hv
    rw [hz,hx,hu,hv,PiLp.smul_apply,smul_eq_mul]
  obtain ⟨F,hF⟩ := D.vectorSobolev_lift₂ (k+1) L h
  exact ⟨F,fun u v => by rw [hF]; exact he u v⟩

private theorem exists_sum {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (J : Y →L[ℝ] Z) (L : Fin d → X →L[ℝ] X →L[ℝ] Y) :
    ∃ B : X →L[ℝ] X →L[ℝ] Y, ∀ u v, J (B u v) = ∑ j, J (L j u v) := by
  exact ⟨∑ j, L j,fun u v => by simp only [_root_.sum_apply,map_sum]⟩

include hd in
theorem highConvection :
    ∃ B : D.vectorSobolev (k+2) →L[ℝ] D.vectorSobolev (k+2) →L[ℝ] D.vectorSobolev (k+1),
    ∀ u v g, D.HasGrad (D.vectorSobolevEmbed (k+2) v) g →
      ∀ᵐ x ∂D.bulk, D.vectorSobolevEmbed (k+1) (B u v) x =
        ∑ j, D.vectorSobolevEmbed (k+2) u x j • g j x := by
  choose F hF using D.exists_highFlux hd k
  let L := fun j => (F j).bilinearComp (ContinuousLinearMap.id ℝ _) (D.vectorSobolevPartial (k+1) j)
  obtain ⟨B,hB⟩ := exists_sum (D.vectorSobolevEmbed (k+1)) L
  refine ⟨B,fun u v g hg => ?_⟩
  have h (j) : ∀ᵐ x ∂D.bulk, D.vectorSobolevEmbed (k+1) (L j u v) x =
      D.vectorSobolevEmbed (k+2) u x j • g j x := by
    have he := hF j u (D.vectorSobolevPartial (k+1) j v)
    rw [D.vectorSobolevPartial_apply _ v hg j] at he
    exact he
  rw [hB]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j => D.vectorSobolevEmbed (k+1) (L j u v)),ae_all_iff.mpr h] with x hx he
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => he j

end NavierStokes.Domain
