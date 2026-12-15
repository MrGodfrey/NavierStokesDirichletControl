module

public import NavierStokes.Strong.Build
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Linear mass and bilinear convection on the Stokes data space -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong


variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}

variable (A : LinearFlow i a b) (N : V →L[ℝ] H →L[ℝ] H)

def Relative (i : V →L[ℝ] H) (N : V →L[ℝ] H →L[ℝ] H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ u g,
    ‖N u g‖ ≤ ‖u‖ * (ε * ‖g‖ + K * ‖ContinuousLinearMap.adjoint i g‖)

theorem LinearFlow.adjoint (z : Data V H a b) :
    ∀ᵐ t ∂timeMeasure a b, ContinuousLinearMap.adjoint i (A.elliptic z t) = A.velocity z t := by
  filter_upwards [(A.solution z).adjoint,Lp.coeFn_sub z.2 (A.rate z)] with t h h'
  change ContinuousLinearMap.adjoint i ((z.2 - A.rate z : Force H a b) t) = _
  rw [h']
  exact h

structure Response (A : LinearFlow i a b) (N : V →L[ℝ] H →L[ℝ] H) where
  mass : Data V H a b →L[ℝ] Force H a b
  conv : Data V H a b →L[ℝ] Data V H a b →L[ℝ] Force H a b
  mass_eq : ∀ z, ∀ᵐ t ∂timeMeasure a b, mass z t = i (A.velocity z t)
  conv_eq : ∀ x y, ∀ᵐ t ∂timeMeasure a b,
    conv x y t = N (A.velocity x t) (A.elliptic y t)

variable {A N}

omit [CompleteSpace H] [CompleteSpace V] in
private theorem force_linear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → Force H a b) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C * ‖x‖)
    (ha : ∀ x y, f (x+y) = f x + f y) (hs : ∀ (r : ℝ) x, f (r • x) = r • f x) :
    ∃ L : X →L[ℝ] Force H a b, ∀ x, L x = f x :=
  ⟨(⟨⟨f,ha⟩,hs⟩ : X →ₗ[ℝ] Force H a b).mkContinuous C h,fun _ => rfl⟩

omit [CompleteSpace H] [CompleteSpace V] in
theorem mass_bound (A : LinearFlow i a b) (z : Data V H a b) :
    ∃ f : Force H a b, (∀ᵐ t ∂timeMeasure a b, f t = i (A.velocity z t)) ∧
      ‖f‖ ≤ 2 * ‖i‖ * Real.sqrt (b-a) * ‖z‖ := by
  obtain ⟨f,hf,hn⟩ := norm_dominated A.ordered z.2 le_rfl
    (show 0 ≤ ‖i‖ * (2 * ‖z‖) by positivity)
    (i.continuous.comp (A.continuous z)).aestronglyMeasurable (by
      filter_upwards with t
      rw [zero_mul,zero_add]
      exact (i.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (A.velocity_le _ _) (norm_nonneg i)))
  refine ⟨f,hf,hn.trans_eq ?_⟩
  ring

omit [CompleteSpace H] [CompleteSpace V] in
theorem conv_bound (A : LinearFlow i a b) (N : V →L[ℝ] H →L[ℝ] H)
    (x y : Data V H a b) :
    ∃ f : Force H a b, (∀ᵐ t ∂timeMeasure a b, f t = N (A.velocity x t) (A.elliptic y t)) ∧
      ‖f‖ ≤ 6 * ‖N‖ * ‖x‖ * ‖y‖ := by
  have hm : AEStronglyMeasurable (fun t => N (A.velocity x t) (A.elliptic y t))
      (timeMeasure a b) :=
    ((N.continuous.comp (continuous_fst (X := V) (Y := H))).clm_apply continuous_snd).comp_aestronglyMeasurable
      (f := fun t => (A.velocity x t,A.elliptic y t))
      ((A.continuous x).aestronglyMeasurable.prodMk (Lp.memLp _).aestronglyMeasurable)
  obtain ⟨f,hf,hn⟩ := norm_dominated A.ordered (A.elliptic y)
    (show 0 ≤ ‖N‖ * (2 * ‖x‖) by positivity) le_rfl hm (by
      filter_upwards with t
      rw [add_zero]
      exact N.le_of_opNorm₂_le_of_le le_rfl (A.velocity_le _ _) le_rfl)
  refine ⟨f,hf,hn.trans ?_⟩
  rw [zero_mul,add_zero]
  exact (mul_le_mul_of_nonneg_left (A.elliptic_le _) (by positivity)).trans_eq (by ring)

omit [CompleteSpace H] [CompleteSpace V] in
theorem response_exists (A : LinearFlow i a b) (N : V →L[ℝ] H →L[ℝ] H) :
    Nonempty (Response A N) := by
  choose m hm hm' using mass_bound A
  choose B hB hB' using conv_bound A N
  obtain ⟨L,hL⟩ := force_linear m _ hm' (by
    intro x y
    apply Lp.ext
    filter_upwards [hm (x+y),hm x,hm y,Lp.coeFn_add (m x) (m y)] with t ht hx hy he
    rw [he,Pi.add_apply,ht,hx,hy,A.add,map_add]) (by
    intro r x
    apply Lp.ext
    filter_upwards [hm (r • x),hm x,Lp.coeFn_smul r (m x)] with t ht hx he
    rw [he,Pi.smul_apply,ht,hx,A.smul,map_smul])
  have h₁ (x y z) : B (x+y) z = B x z + B y z := by
    apply Lp.ext
    filter_upwards [hB (x+y) z,hB x z,hB y z,Lp.coeFn_add (B x z) (B y z)] with t ht hx hy he
    rw [he,Pi.add_apply,ht,hx,hy,A.add,map_add,add_apply]
  have h₂ (r : ℝ) (x z) : B (r • x) z = r • B x z := by
    apply Lp.ext
    filter_upwards [hB (r • x) z,hB x z,Lp.coeFn_smul r (B x z)] with t ht hx he
    rw [he,Pi.smul_apply,ht,hx,A.smul,map_smul,smul_apply]
  have h₃ (x y z) : B x (y+z) = B x y + B x z := by
    apply Lp.ext
    filter_upwards [hB x (y+z),hB x y,hB x z,Lp.coeFn_add (B x y) (B x z),
      Lp.coeFn_add (A.elliptic y) (A.elliptic z)] with t ht hy hz he ha
    rw [he,Pi.add_apply,ht,hy,hz,map_add,ha,Pi.add_apply,map_add]
  have h₄ (r : ℝ) (x z) : B x (r • z) = r • B x z := by
    apply Lp.ext
    filter_upwards [hB x (r • z),hB x z,Lp.coeFn_smul r (B x z),
      Lp.coeFn_smul r (A.elliptic z)] with t ht hz he ha
    rw [he,Pi.smul_apply,ht,hz,map_smul,ha,Pi.smul_apply,map_smul]
  refine ⟨⟨L,(LinearMap.mk₂ ℝ B h₁ h₂ h₃ h₄).mkContinuous₂ _ hB',?_,hB⟩⟩
  intro z
  rw [hL]
  exact hm z

end NavierStokes.Strong
