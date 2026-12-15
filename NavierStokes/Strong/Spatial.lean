module

public import NavierStokes.Spaces.GeneralRellichFour
public import NavierStokes.Spaces.Variation
public import NavierStokes.Spaces.Convection
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From qualitative Stokes H² regularity to quantitative derivative bounds -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

private theorem factor {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Y →L[ℝ] Z) (B : X →L[ℝ] Z) (hi : Function.Injective A)
    (h : ∀ x, ∃ y, A y = B x) :
    ∃ S : X →L[ℝ] Y, ∀ x, A (S x) = B x := by
  choose f hf using h
  let L : X →ₗ[ℝ] Y := {
    toFun := f
    map_add' := by intro x y; apply hi; rw [map_add,hf,hf,hf,map_add]
    map_smul' := by intro c x; apply hi; rw [map_smul,hf,hf,map_smul]; rfl }
  have hl : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u x y hu hy => hi ?_
    have he : A ∘ (L ∘ u) = B ∘ u := funext fun n => hf _
    exact (tendsto_nhds_unique (((A.continuous.tendsto _).comp hy).congr
      (congrFun he)) ((B.continuous.tendsto _).comp hu)).trans (hf x).symm
  exact ⟨⟨L,hl⟩,hf⟩

variable {n : ℕ} {D : Domain n}

/-- Every directional derivative of the form resolvent belongs to H¹. -/
def StokesH2 (D : Domain n) : Prop :=
  ∀ (g : D.Velocity) (j : Fin n), D.H1 ((D.VAdjoint g).val.snd j)

def derivative (D : Domain n) (j : Fin n) : D.Velocity →L[ℝ] D.Velocity :=
  (PiLp.proj 2 (fun _ : Fin n => D.Velocity) j).comp
    ((WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point n))).comp
      (D.VGraph.subtypeL.comp D.VAdjoint))

theorem StokesH2.bounded (h : StokesH2 D) (j : Fin n) :
    ∃ S : D.Velocity →L[ℝ] D.gradientGraph (Point n),
      ∀ g, D.H1Embed (S g) = (D.VAdjoint g).val.snd j := by
  refine factor D.H1Embed (derivative D j) D.H1Embed_injective ?_
  intro g
  obtain ⟨v,hv⟩ := h g j
  exact ⟨⟨WithLp.toLp 2 ((D.VAdjoint g).val.snd j,v),hv⟩,rfl⟩

private theorem absorb_four {x y z C ε : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hC : 0 ≤ C) (he : 0 < ε) (h : x^4 ≤ y * (C*z)^3) :
    x ≤ ε * z + (C/ε)^3 * y := by
  rcases le_or_gt x (ε*z) with hle | hlt
  · exact hle.trans (le_add_of_nonneg_right (by positivity))
  have hp := (mul_nonneg he.le hz).trans_lt hlt
  have hb : C * z ≤ C/ε * x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_assoc,mul_comm z]
    exact mul_le_mul_of_nonneg_left hlt.le hC
  refine le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_iff_left₀ (pow_pos hp 3)).mp ?_)
  have ht := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 3) hy)
  rw [mul_pow] at ht
  linarith only [ht]

theorem StokesH2.four (h : StokesH2 D) (hd : n = 2 ∨ n = 3) (j : Fin n) :
    ∃ G : D.Velocity →L[ℝ] D.VelocityFour,
      (∀ g, ⇑(G g) =ᵐ[D.bulk] (D.VAdjoint g).val.snd j) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ g,
        ‖G g‖ ≤ ε * ‖g‖ + K * ‖D.VAdjoint g‖ := by
  obtain ⟨S,hS⟩ := h.bounded j
  let G := (D.fourEmbed (Point n) hd).comp S
  refine ⟨G,fun g => ?_,fun ε he => ?_⟩
  · rw [← hS]
    exact Domain.fourEmbed_ae hd _
  · have hc := D.sobolevSixConst_nonneg hd
    let C := D.sobolevSixConst hd * ‖S‖
    have hC : 0 ≤ C := by unfold C; positivity
    refine ⟨(C/ε)^3,by positivity,fun g => ?_⟩
    refine absorb_four (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hC he ?_
    refine (D.fourEmbed_interpolation hd (S g)).trans ?_
    rw [hS]
    have hj : ‖(D.VAdjoint g).val.snd j‖ ≤ ‖D.VAdjoint g‖ :=
      (PiLp.norm_apply_le _ j).trans (WithLp.norm_snd_le D.Velocity _)
    unfold C
    rw [mul_assoc]
    exact mul_le_mul hj (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (S.le_opNorm g) hc) 3) (by positivity) (norm_nonneg _)

end NavierStokes.Strong
