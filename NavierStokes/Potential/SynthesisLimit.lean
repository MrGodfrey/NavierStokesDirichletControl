module

public import NavierStokes.Potential.SynthesisTime
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Stability of time Cᵏ convergence under products and bounded linear maps -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Synthesis.TimeLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {I : Set ℝ} {k : ℕ}

theorem map {f : ℝ → E} {F : ℕ → ℝ → E} (h : TimeLimit I k F f) (L : E →L[ℝ] H) :
    TimeLimit I k (fun n => L ∘ F n) (L ∘ f) := by
  induction k generalizing F f with
  | zero =>
    refine ⟨L.contDiff.comp h.smooth,fun n => L.contDiff.comp (h.seq n),?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa using L.uniformContinuous.comp_tendstoUniformlyOn h.base
  | succ k ih =>
    refine TimeLimit.succ (L.contDiff.comp h.smooth) (fun n => L.contDiff.comp (h.seq n))
      (L.uniformContinuous.comp_tendstoUniformlyOn h.base) ?_
    have he {u : ℝ → E} (hu : ContDiff ℝ ∞ u) : deriv (L ∘ u) = L ∘ deriv u :=
      funext fun t => (L.hasFDerivAt.comp_hasDerivAt t
        (hu.differentiable (by simp) t).hasDerivAt).deriv
    simp_rw [he h.smooth,fun n => he (h.seq n)]
    exact ih h.diff

theorem const {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : TimeLimit I k (fun _ => f) f :=
  ⟨hf,fun _ => hf,fun _ _ => Metric.tendstoUniformlyOn_iff.mpr fun _ hε =>
    Eventually.of_forall fun _ _ _ => (dist_self _).trans_lt hε⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {f g : ℝ → A} {F G : ℕ → ℝ → A}

private theorem uniform_mul (hI : IsCompact I) (h : TimeLimit I k F f) (h' : TimeLimit I k G g) :
    TendstoUniformlyOn (F*G) (f*g) atTop I := by
  have : CompactSpace I := isCompact_iff_compactSpace.mp hI
  let B := fun {f : ℝ → A} (hf : ContDiff ℝ ∞ f) =>
    BoundedContinuousFunction.mkOfCompact (⟨fun t : I => f t.val,
      hf.continuous.comp continuous_subtype_val⟩ : C(I,A))
  have ht {u : ℝ → A} {U : ℕ → ℝ → A} (hu : TimeLimit I k U u) :
      Tendsto (fun n => B (hu.seq n)) atTop (𝓝 (B hu.smooth)) :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hu.base)
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ((ht h).mul (ht h')))

theorem mul (h : TimeLimit I k F f) (h' : TimeLimit I k G g) (hI : IsCompact I) :
    TimeLimit I k (F*G) (f*g) := by
  induction k generalizing F G f g with
  | zero =>
    refine ⟨h.smooth.mul h'.smooth,fun n => (h.seq n).mul (h'.seq n),?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa only [iteratedDeriv_zero] using uniform_mul hI h h'
  | succ k ih =>
    refine TimeLimit.succ (h.smooth.mul h'.smooth) (fun n => (h.seq n).mul (h'.seq n))
      (uniform_mul hI h h') ?_
    have he {u v : ℝ → A} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
        deriv (u*v) = deriv u * v + u * deriv v :=
      funext fun t => deriv_mul (hu.differentiable (by simp) t) (hv.differentiable (by simp) t)
    simp_rw [Pi.mul_apply,he h.smooth h'.smooth,fun n => he (h.seq n) (h'.seq n)]
    exact (ih h.diff h'.lower).add (ih h.lower h'.diff)

end NavierStokes.Synthesis.TimeLimit
