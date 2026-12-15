module

public import NavierStokes.Remainder.StrainResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fast-gradient estimate on all of the Dirichlet form domain -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


variable [NeZero d] {κ : ℝ} {A : Point d → SpatialEnd d}

private theorem strain_rep (ha : D.SmoothSolenoidal (G.slice t))
    (hh : D.Hardy H) (hκ : 0 ≤ κ) (hk : κ * H^2 ≤ 1/8) (hA : Continuous A)
    (hb : ∀ x ∈ D.carrier, D.wallDist x^2 * ‖fderiv ℝ (G.slice t) x - δ⁻¹ • A x‖ ≤
      M*D.wallDist x^2+κ)
    (hv : D.Represents v.val W) (hs : tsupport W ⊆ D.carrier) :
    ⟪G.forward D t v,D.VEmbed v⟫ + δ⁻¹ * ⟪strainOf D hA (D.VEmbed v),D.VEmbed v⟫ ≤
      ‖v‖^2/8 + (1+M)*‖D.VEmbed v‖^2 := by
  obtain ⟨r,hr,hr'⟩ := hh v
  obtain ⟨q,hq,hq'⟩ := strainOf_ae hA (D.VEmbed v)
  let k := fun x => fderiv ℝ W x (G.slice t x)
  have hc : Continuous k :=
    (hv.1.continuous_fderiv (by simp)).clm_apply (G.slice_smooth t).continuous
  let l := (D.continuous_mem_bulk hc).toLp _
  have hl : ⇑l =ᵐ[D.bulk] k := (D.continuous_mem_bulk hc).coeFn_toLp
  have hl' := transport_wall_zero (u := D.VEmbed v) ha hv.1 hs hv.2.1 hl
  have hp : ⇑(G.forward D t v) =ᵐ[D.bulk] fun x =>
      D.VEmbed v x - l x - fderiv ℝ (G.slice t) x (D.VEmbed v x) := by
    filter_upwards [G.forward_smooth_ae ha hv,hv.2.1,hl] with x he hu hx
    rw [he,VEmbed_apply,hu,hx]
  have he := residual_work hp hq' hr' hb
  rw [hl',add_zero] at he
  rw [hq]
  have he' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) hκ
  linarith only [he,he',mul_le_mul_of_nonneg_right hk (sq_nonneg ‖v‖)]

theorem strain_work (ha : D.SmoothSolenoidal (G.slice t))
    (hh : D.Hardy H) (hκ : 0 ≤ κ) (hk : κ * H^2 ≤ 1/8) (hA : Continuous A)
    (hb : ∀ x ∈ D.carrier, D.wallDist x^2 * ‖fderiv ℝ (G.slice t) x - δ⁻¹ • A x‖ ≤
      M*D.wallDist x^2+κ) (v : D.VGraph) :
    ⟪G.forward D t v,D.VEmbed v⟫ + δ⁻¹ * ⟪strainOf D hA (D.VEmbed v),D.VEmbed v⟫ ≤
      ‖v‖^2/8 + (1+M)*‖D.VEmbed v‖^2 := by
  obtain ⟨w,hw,ht⟩ := D.VGraph_smooth_approx v
  have hu := (D.VEmbed.continuous.tendsto _).comp ht
  have hp := ((G.forward D t).continuous.tendsto _).comp ht
  have hq := ((strainOf D hA).continuous.tendsto _).comp hu
  refine le_of_tendsto_of_tendsto
    ((hp.inner (𝕜 := ℝ) hu).add ((hq.inner (𝕜 := ℝ) hu).const_mul δ⁻¹))
    (((ht.norm.pow 2).div_const 8).add ((hu.norm.pow 2).const_mul (1+M)))
    (Eventually.of_forall fun n => ?_)
  obtain ⟨W,hW,_,hs,_⟩ := (D.mem_smoothSolenoidalJets_iff _).mp (hw n)
  exact strain_rep (v := w n) ha hh hκ hk hA hb hW hs

end NavierStokes.Remainder
