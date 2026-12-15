module

public import NavierStokes.Strong.Quadratic
public import NavierStokes.Linear.Mass
import Mathlib.Tactic.Linarith

/-! # Kinetic energy after the control has switched off -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open Linear

section Generic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}


omit [CompleteSpace V] in
private theorem mass_tail {x : V} {f d : ℝ → H} {w : ℝ → V} {M : ℝ}
    {B : ℝ → V →L[ℝ] H} (h : Linear.Solution i B a b x f w d)
    (hab : a ≤ b) (hB : BoundedDrift B a b M)
    (hf : ∀ᵐ t ∂timeMeasure a b, ⟪i (w t),f t⟫ = 0) :
    ‖i (w b)‖^2 + (∫ r in a..b, ‖w r‖^2) ≤ Real.exp (M^2*(b-a)) * ‖i (w a)‖^2 := by
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (h.strong.ac hab)
  have he : AbsolutelyContinuousOnInterval (fun r => ‖i (w r)‖ ^ 2) a b := by
    simpa only [sq,Function.comp_def,Pi.mul_def] using hn.mul hn
  apply Linear.energy_scalar hab he (h.strong.continuous.norm.pow 2) (fun _ _ => sq_nonneg _)
  filter_upwards [h.strong.derivative hab,h.strong.equation,hf,ae_restrict_mem measurableSet_Ioo]
    with r hd ht hg hr
  have hp := ht (w r)
  rw [rhs,inner_add_right,hg,zero_add,real_inner_self_eq_norm_sq] at hp
  have hb := ((B r).le_opNorm (w r)).trans
    (mul_le_mul_of_nonneg_right (hB.bound r (Ioo_subset_Icc_self hr)) (norm_nonneg _))
  have hk := (real_inner_le_norm (i (w r)) (B r (w r))).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have hr' := hd.norm_sq
  simp only [Function.comp_def] at hr'
  refine ⟨hr'.differentiableAt.hasDerivAt,?_⟩
  rw [hr'.deriv,Pi.pow_apply]
  nlinarith only [hp,hk,sq_nonneg (M*‖i (w r)‖-‖w r‖)]

def Kinetic (i : V →L[ℝ] H) (w : ℝ → V) (s t M : ℝ) : Prop :=
  ‖i (w t)‖^2 + (∫ r in s..t, ‖w r‖^2) ≤ Real.exp (M^2*(t-s)) * ‖i (w s)‖^2

omit [CompleteSpace V] in
private theorem mass_sub {x : V} {f d : ℝ → H} {w : ℝ → V} {M s t : ℝ}
    {B : ℝ → V →L[ℝ] H} (h : Linear.Solution i B a b x f w d)
    (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b)
    (hB : BoundedDrift B s t M)
    (hf : ∀ᵐ r ∂timeMeasure s t, ⟪i (w r),f r⟫ = 0) :
    Kinetic i w s t M :=
  mass_tail (h.restrict ha hst hb) hst hB hf

end Generic

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}
    {F : NavierStokes.Force n}

variable {B C : ℝ → Domain.HilbertMap D.VGraph D.Velocity} {u : ℝ → D.VGraph} {e l : ℝ → D.Velocity}
    {r : ℝ} {A : LinearFlow (V := D.VGraph) (H := D.Velocity) D.VEmbed a b} {R : Response A N}

variable {q : Force D.Velocity a b} {m s t M : ℝ}

set_option maxHeartbeats 400000

theorem Perturbation.cancel_tail (h : Perturbation hd B a b x f w d q m)
    (ha : a ≤ s) (hb : t ≤ b)
    (hf : ∀ᵐ r ∂timeMeasure s t, f r = 0) :
    ∀ᵐ r ∂timeMeasure s t, ⟪D.VEmbed (w r),(f - ⇑q) r⟫ = 0 := by
    have hm : timeMeasure s t ≤ timeMeasure a b := Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
    filter_upwards [ae_mono hm h.quadratic,hf] with r hq hr
    rw [Pi.sub_apply,hr,inner_sub_right,inner_zero_right,hq]
    linarith only [D.trilinear_skew hd (w r) (w r) (w r)]

theorem Perturbation.mass_tail (h : Perturbation hd B a b x f w d q m)
    (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) B s t M)
    (hf : ∀ᵐ r ∂timeMeasure s t, f r = 0) :
    Kinetic (V := D.VGraph) (H := D.Velocity) D.VEmbed w s t M := by
  have h1 := h.equation
  have h2 := h.cancel_tail ha hb hf
  generalize (f - ⇑q) = j at h1 h2
  exact mass_sub h1 ha hst hb hB h2

end NavierStokes.Strong
