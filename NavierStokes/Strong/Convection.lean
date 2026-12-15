module

public import NavierStokes.Strong.Reference
public import NavierStokes.Strong.Spatial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The physical convection force and its relative bound -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

private theorem finite_estimate {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}
    (J : X →L[ℝ] Z) (A : Y →L[ℝ] X) (F : Fin n → Z →L[ℝ] Z →L[ℝ] Y)
    (hF : ∀ j u v, ‖F j u v‖ ≤ ‖u‖ * ‖v‖) (G : Fin n → Y →L[ℝ] Z)
    (hG : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ g,
      ‖G j g‖ ≤ ε * ‖g‖ + K * ‖A g‖) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u g,
      ‖∑ j, F j (J u) (G j g)‖ ≤ ‖u‖ * (ε * ‖g‖ + K * ‖A g‖) := by
  let δ := ε / (‖J‖ * n + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have ha : ‖J‖ * n * δ ≤ ε := by
    have hh : δ * (‖J‖ * n + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hd]
  choose K hK hk using fun j => hG j δ hd
  refine ⟨‖J‖ * ∑ j, K j,mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => hK i),
    fun u g => ?_⟩
  calc
    _ ≤ ∑ j, (‖J‖ * ‖u‖) * (δ * ‖g‖ + K j * ‖A g‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (hF _ _ _).trans ?_)
      exact mul_le_mul (J.le_opNorm u) (hk j g) (norm_nonneg _) (by positivity)
    _ = ‖u‖ * (‖J‖ * n * δ * ‖g‖ + (‖J‖ * ∑ j, K j) * ‖A g‖) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul]
      ring
    _ ≤ _ := by gcongr

variable {n : ℕ} {D : Domain n}

variable (D : Domain n) (hd : n = 2 ∨ n = 3)
    (G : Fin n → D.Velocity →L[ℝ] D.VelocityFour)

def convection : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity :=
  ∑ j, (D.flux j).bilinearComp (D.VEmbedFour hd) (G j)

theorem convection_apply (u : D.VGraph) (g : D.Velocity) :
    convection D hd G u g = ∑ j, D.flux j (D.VEmbedFour hd u) (G j g) := by
  simp only [convection,sum_apply]
  rfl

set_option maxHeartbeats 650000 in
theorem convection_realizes
    (hG : ∀ j g, ⇑(G j g) =ᵐ[D.bulk] (D.VAdjoint g).val.snd j) :
    Realizes D hd (convection D hd G) := by
  intro u g z
  change ⟪D.VEmbed z,convection D hd G u g⟫ = D.trilinear hd u (D.VAdjoint g) z
  rw [convection_apply,inner_sum,D.trilinear_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.flux_ae j (D.VEmbedFour hd u) (G j g),D.VEmbedFour_ae hd u,hG j g]
    with x hx hu hg
  rw [hx,inner_smul_right,hu,hg,real_inner_comm]

variable {D}

/-- The bulk representative, including the component normal to the solenoidal space. -/
def Advects (D : Domain n) (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity) : Prop :=
  ∀ u g, ∀ᵐ x ∂D.bulk, N u g x = ∑ j, D.VEmbed u x j • (D.VAdjoint g).val.snd j x

theorem convection_advects
    (hG : ∀ j g, ⇑(G j g) =ᵐ[D.bulk] (D.VAdjoint g).val.snd j) :
    Advects D (convection D hd G) := by
  intro u g
  rw [convection_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j => D.flux j (D.VEmbedFour hd u) (G j g)),D.VEmbedFour_ae hd u,
      ae_all_iff.mpr (fun j => D.flux_ae j (D.VEmbedFour hd u) (G j g)),
      ae_all_iff.mpr (fun j => hG j g)] with x hx hu hf hg
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [hf j,hg j,hu]

theorem StokesH2.physical_exists (h : StokesH2 D) (hd : n = 2 ∨ n = 3) :
    ∃ N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity,
      Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N ∧ Realizes D hd N ∧ Advects D N := by
  choose G hG hg using h.four hd
  refine ⟨convection D hd G,?_,convection_realizes D hd G hG,
    convection_advects hd G hG⟩
  intro ε he
  obtain ⟨K,hK,hb⟩ := finite_estimate (X := D.VGraph) (Y := D.Velocity) (Z := D.VelocityFour)
    (D.VEmbedFour hd) D.VAdjoint D.flux D.flux_le G hg he
  refine ⟨K,hK,fun u g => ?_⟩
  rw [convection_apply]
  exact hb _ _

theorem StokesH2.convection_exists (h : StokesH2 D) (hd : n = 2 ∨ n = 3) :
    ∃ N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity,
      Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N ∧ Realizes D hd N := by
  obtain ⟨N,hr,hs,_⟩ := h.physical_exists hd
  exact ⟨N,hr,hs⟩

end NavierStokes.Strong
