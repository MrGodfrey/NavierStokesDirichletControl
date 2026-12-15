module

public import NavierStokes.Strong.Linear
public import NavierStokes.Strong.Small
import Mathlib.Tactic.Linarith

/-! # Uniform existence on bounded sets of data

The unknown in the contraction is the initial value paired with the full
right hand side of the coercive form equation. The first coordinate is
unchanged. The second includes the mass correction and convection.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong


variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}


variable {N : V →L[ℝ] H →L[ℝ] H} {A : LinearFlow i a b} (R : Response A N)

structure Solution (i : V →L[ℝ] H) (N : V →L[ℝ] H →L[ℝ] H)
    (a b : ℝ) (x : V) (f : ℝ → H) (w : ℝ → V) (d g : ℝ → H) : Prop where
  initial : w a = x
  continuous : ContinuousOn w (Icc a b)
  rate : MemLp d 2 (timeMeasure a b)
  elliptic : MemLp g 2 (timeMeasure a b)
  primitive : ∀ t ∈ Icc a b, i (w t) = i x + ∫ s in Ioc a t, d s
  adjoint : ∀ᵐ t ∂timeMeasure a b, ContinuousLinearMap.adjoint i (g t) = w t
  equation : ∀ᵐ t ∂timeMeasure a b, d t + g t = f t + i (w t) - N (w t) (g t)

/-- The elliptic variable is the actual forcing minus the time derivative. -/
theorem Response.solution {z y : Data V H a b} (h : y = z + R.L y + R.B y y) :
    Solution i N a b z.1 z.2 (A.velocity y) (A.rate y) (A.elliptic y) := by
  have h₁ : y.1 = z.1 := by
    have he : y.1 = z.1 + 0 + 0 := congrArg Prod.fst h
    simpa using he
  have h₂ : y.2 = z.2 + R.mass y + -(R.conv y y) := congrArg Prod.snd h
  have hs := A.solution y
  refine ⟨hs.initial.trans h₁,hs.continuous,hs.rate,Lp.memLp _,?_,A.adjoint y,?_⟩
  · intro t ht
    rw [← h₁]
    exact hs.primitive t ht
  · have he : A.rate y + A.elliptic y = z.2 + R.mass y - R.conv y y := by
      change A.rate y + (y.2 - A.rate y) = _
      rw [add_sub_cancel,sub_eq_add_neg]
      exact h₂
    filter_upwards [Lp.coeFn_add (A.rate y) (A.elliptic y),Lp.coeFn_sub (z.2 + R.mass y)
      (R.conv y y),Lp.coeFn_add z.2 (R.mass y), R.mass_eq y,R.conv_eq y y]
      with t ht hu hv hm hc
    rw [Pi.add_apply] at ht
    rw [← ht,he,hu,Pi.sub_apply,hv,Pi.add_apply,hm,hc]

structure Solver (R : Response A N) (r : ℝ) where
  small : ‖R.L‖ + 4 * bnorm R.B * r ≤ 1/2
  value : Data V H a b → Data V H a b
  fixed : ∀ z, ‖z‖ ≤ r → value z = z + R.L (value z) + R.B (value z) (value z)
  bound : ∀ z, ‖z‖ ≤ r → ‖value z‖ ≤ 2 * ‖z‖
  stable : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖value x - value y‖ ≤ 2 * ‖x-y‖

variable {R} {r : ℝ}

theorem solver_exists (hs : ‖R.L‖ + 4 * bnorm R.B * r ≤ 1/2)
    : Nonempty (Solver R r) := by
  classical
  have he (z : Data V H a b) : ∃ w : Data V H a b, ‖z‖ ≤ r →
      w = z + R.L w + R.B w w ∧ ‖w‖ ≤ 2 * ‖z‖ ∧
      ∀ x y, ‖y‖ ≤ 2*r → y = x + R.L y + R.B y y → ‖w-y‖ ≤ 2 * ‖z-x‖ := by
    by_cases hz : ‖z‖ ≤ r
    · obtain ⟨w,hw,hb,_,hk⟩ := Energy.small_linear_quadratic R.L R.B
        (K := bnorm R.B) le_rfl hz hs
      exact ⟨w,fun _ => ⟨hw,hb,hk⟩⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose y hy using he
  refine ⟨⟨hs,y,fun z hz => (hy z hz).1,fun z hz => (hy z hz).2.1,?_⟩⟩
  intro u v hu hv
  exact (hy u hu).2.2 _ _ ((hy v hv).2.1.trans (by gcongr)) (hy v hv).1

theorem Relative.local_solver (h : Relative i N) (hc : IsCompactOperator i)
    (hi : Function.Injective i) (hr : 0 ≤ r) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a b : ℝ} (hab : a ≤ b), b-a < T →
      ∃ R : Response (linearFlow hc hi hab) N, Nonempty (Solver R r) := by
  obtain ⟨T,hT,ht⟩ := h.small_time hr
  refine ⟨T,hT,fun {a b} hab hlen => ?_⟩
  obtain ⟨R⟩ := response_exists (linearFlow hc hi hab) N
  exact ⟨R,solver_exists (ht R hlen)⟩

end NavierStokes.Strong
