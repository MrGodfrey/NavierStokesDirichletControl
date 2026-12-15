module

public import NavierStokes.NormalOuter.LineFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angle dependent residuals with a common radial majorant -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


abbrev Family (d : ℕ) := ℝ → SpaceTime d → Point d

variable {P Q : Family d}


structure Sheet (T : D.TubeWidth) (J : Set ℝ) (l : ℕ) (δ : ℝ)
    (p : ℝ × ℝ) (B : ℝ) (P : Family d) : Prop where
  smooth : ContDiff ℝ ∞ P.uncurry
  odd : NormalOuter.Anti P
  quiet : ∀ θ, Quiet D J (P θ)
  away : ∀ θ t x, x ∉ T.core → P θ (t,x) = 0
  bound : ∀ θ t, ∀ x ∈ D.carrier, x ∈ T.core → JetBound l (fun u => P θ (u,x)) t
    (major p (T.depth x/δ)*B)

theorem Sheet.add (h : Sheet T J l δ p A P) (g : Sheet T J l δ p B Q) :
    Sheet T J l δ p (A+B) (P+Q) := by
  refine ⟨h.smooth.add g.smooth,fun θ => ?_,fun θ t ht x hx => ?_,fun θ t x hx => ?_,
    fun θ t x hx hc => ?_⟩
  · rw [Pi.add_apply,h.odd,g.odd,Pi.add_apply,neg_add]
  · simp only [Pi.add_apply,h.quiet θ t ht x hx,g.quiet θ t ht x hx,add_zero]
  · simp only [Pi.add_apply,h.away θ t x hx,g.away θ t x hx,add_zero]
  rw [mul_add]
  exact (h.bound θ t x hx hc).add (g.bound θ t x hx hc)
    ((NormalOuter.slice_smooth h.smooth θ).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    ((NormalOuter.slice_smooth g.smooth θ).comp (contDiff_id.prodMk contDiff_const)).contDiffAt

theorem Sheet.scale (h : Sheet T J l δ p A P) (a : ℝ) :
    Sheet T J l δ p (‖a‖*A) (a • P) := by
  refine ⟨h.smooth.const_smul a,fun θ => ?_,fun θ t ht x hx => ?_,fun θ t x hx => ?_,
    fun θ t x hx hc => ?_⟩
  · rw [Pi.smul_apply,h.odd,smul_neg,Pi.smul_apply]
  · simp only [Pi.smul_apply,h.quiet θ t ht x hx,smul_zero]
  · simp only [Pi.smul_apply,h.away θ t x hx,smul_zero]
  rw [mul_left_comm]
  exact jet_scale ((NormalOuter.slice_smooth h.smooth θ).comp
    (contDiff_id.prodMk contDiff_const)).contDiffAt (h.bound θ t x hx hc) a

theorem Sheet.mono (h : Sheet T J l δ p A P) (hp : 0 ≤ p.1) (he : A ≤ B) :
    Sheet T J l δ p B P :=
  ⟨h.smooth,h.odd,h.quiet,h.away,fun θ t x hx hc => (h.bound θ t x hx hc).mono
    (mul_le_mul_of_nonneg_left he (mul_nonneg hp (Real.exp_pos _).le))⟩

theorem Sheet.small (h : Sheet T J l δ p A P) (hp : 0 ≤ p.1) (hA : 0 ≤ A)
    (hd : δ ∈ Ioc 0 1) : Sheet T J l δ p A (δ • P) :=
  (h.scale δ).mono hp (mul_le_of_le_one_left hA (by rw [Real.norm_of_nonneg hd.1.le]; exact hd.2))

theorem Sheet.result (h : Sheet T J l δ p A P) (hp : 0 ≤ p.1) (hc : 0 < p.2) (hA : 0 ≤ A)
    (hd : 0 < δ) (θ t : ℝ) (hx : x ∈ D.carrier) :
    JetBound l (fun u => P θ (u,x)) t (p.1*A*envelope D p.2 δ x) := by
  by_cases hh : x ∈ T.core
  · apply (h.bound θ t x hx hh).mono
    unfold major envelope
    rw [mul_right_comm,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right
      (T.infDist_le_depth (T.core_subset hh) hx) hd.le) (neg_nonpos.mpr hc.le)
  rw [show (fun u => P θ (u,x)) = fun _ => 0 from funext fun u => h.away _ _ _ hh]
  exact (jet_zero _ _).mono (mul_nonneg (by positivity) (Real.exp_pos _).le)

end NavierStokes.BoundaryDirection.NormalLine
