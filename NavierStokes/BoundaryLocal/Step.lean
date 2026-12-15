module

public import NavierStokes.BoundaryLocal.TotalMomentum
public import NavierStokes.BoundaryLocal.TotalTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Data and uniform estimates for the linear boundary step -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)}

/-- A single strong trajectory and wall control, with quantitative bounds at
every differential order. The spatial H² and time derivative norms use the
actual weak derivatives on the old domain. -/
structure Step (D : Domain d) (G : Background d) (K : Set (Point d))
    (a h σ : ℝ) (x : D.VGraph) (u : ℝ → D.gradientGraph (Point d))
    (e : D.Path) (g : SpaceTime d → Point d) (R : ℝ) (N : ℕ → ℕ) : Prop where
  initial : u a = D.toH1Graph x
  state : StrongState D a (a+h) u e (R*σ⁻¹)
  div : ∀ t, D.DivFree (D.H1Embed (u t))
  pressure : ∃ p : ℝ → D.Bulk ℝ, MemLp p 2 (timeMeasure a (a+h)) ∧
    ∀ᵐ t ∂timeMeasure a (a+h), MomentumAt D G t (u t).val (e t) (p t) 0
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  support : tsupport g ⊆ Icc (a+σ) (a+7*h/8) ×ˢ univ
  wall : ∀ i, D.wallSupport (fun p => g p i) ⊆ Icc (a+σ) (a+7*h/8) ×ˢ K
  trace : ∀ t, ∃ z : D.Wall (Point d), D.HasTrace (D.H1Embed (u t)) z ∧
    ⇑z =ᵐ[D.surface] fun y => g (t,y)
  flux : ∀ t, ∫ y, ⟪g (t,y),D.normal y⟫ ∂D.surface = 0
  derivatives : ∀ l t, ∀ y ∈ closure D.carrier, ‖iteratedFDeriv ℝ l g (t,y)‖ ≤ R * σ⁻¹^(N l)
  terminal : ∀ t ∈ Icc (a+7*h/8) (a+h),
    D.H1Embed (u t) ∈ D.V ∧ ‖D.H1Embed (u t)‖ ≤ R * Real.sqrt σ

variable [NeZero d] (E : D.Enlargement Γ) (G : Background d) (hd : d = 2 ∨ d = 3) (p q : ℝ)

include hd in
theorem wall_powers :
    ∃ N : ℕ → ℕ, ∀ {K : Set (Point d)} {a h σ R : ℝ}
        {y : E.G.VGraph} {F : NavierStokes.Force d} {w : ℝ → E.G.VGraph} {e : E.G.Path}
        {g : SpaceTime d → Point d},
      SmoothControl E.G G K a h y σ R F w e → Wall E a h σ (E.G.massInclusion ∘ w) g →
      p ≤ a → a+h ≤ q → 0 < σ → σ ≤ 1/12 → σ ≤ h/12 →
      ∀ l t, ∀ x ∈ closure D.carrier, ‖iteratedFDeriv ℝ l g (t,x)‖ ≤ R * σ⁻¹^(N l) := by
  choose C hC N hc using Wall.estimate E G hd p q
  choose L _ hl using fun l => exists_nat_pow_near (hC l) (by norm_num : (1:ℝ) < 12)
  refine ⟨fun l => (L l + 1) + N l,?_⟩
  intro K a h σ R y F w e g H hg ha hb hσ hs hh l t x hx
  have hR := (norm_nonneg _).trans H.load
  have he : 12 ≤ σ⁻¹ := (le_inv_comm₀ (by norm_num) hσ).mpr (by simpa using hs)
  refine (hc l H hg ha hb hσ (by linarith) hh t x hx).trans ?_
  rw [pow_add,mul_comm R]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((hl l).le.trans (pow_le_pow_left₀ (by norm_num) he _)) (by positivity)) hR

theorem absorb_cost (C B : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ R : ℝ, 0 ≤ R →
      B * (Real.exp (C*(h^4)⁻¹) * R) ≤ Real.exp (L*(h^4)⁻¹) * R := by
  refine ⟨|B| + |C| + 1,by linarith [abs_nonneg B,abs_nonneg C],?_⟩
  intro h hh R hR
  have h₁ := hh.1
  have hc : 1 ≤ (h^4)⁻¹ := (one_le_inv₀ (by positivity)).mpr
    (pow_le_one₀ hh.1.le hh.2)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hR
  refine (mul_le_mul_of_nonneg_right ((le_abs_self B).trans
    (show |B| ≤ Real.exp |B| by linarith [Real.add_one_le_exp |B|])) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    linarith [le_mul_of_one_le_right (abs_nonneg B) hc,
      mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans hc)])

end NavierStokes.Linear.Boundary
