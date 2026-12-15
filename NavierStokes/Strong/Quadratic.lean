module

public import NavierStokes.Strong.Difference
public import NavierStokes.Strong.Body
import Mathlib.Tactic.Linarith

/-! # Quantitative quadratic remainder in the unprojected bulk space -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

private theorem bnorm_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X →L[ℝ] X) : 0 ≤ bnorm T := norm_nonneg T

section Generic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}

variable {N : V →L[ℝ] H →L[ℝ] H} {A : LinearFlow i a b}
    {R : Response A N} {r : ℝ} (S : Solver R r)

def Solver.quadratic (p q : Data V H a b) :=
  R.conv (S.value p - S.value q) (S.value p - S.value q)

omit [CompleteSpace V] [CompleteSpace H] in
theorem Solver.quadratic_le {p q : Data V H a b} (hr : 1 ≤ r)
    (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r) : ‖S.quadratic p q‖ ≤ ‖p-q‖^2 / 2 := by
  let y := S.value p - S.value q
  have h : bnorm R.B ≤ 1/8 := by
    have hm := mul_le_mul_of_nonneg_left hr (bnorm_nonneg R.B)
    have hh := S.small
    linarith only [hm,hh,norm_nonneg R.L]
  have he : ‖R.B y y‖ = ‖S.quadratic p q‖ := by
    change ‖((0 : V),-(R.conv y y))‖ = ‖R.conv y y‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_neg]
  have hs : ‖y‖ ≤ 2 * ‖p-q‖ := S.stable p q hp hq
  rw [← he]
  refine (R.B.le_opNorm₂ y y).trans ?_
  calc
    _ ≤ 1/8 * (2 * ‖p-q‖) * (2 * ‖p-q‖) := by gcongr
    _ = _ := by ring

abbrev driftNorm (T : V →L[ℝ] H) : ℝ := ‖T‖

structure BoundedDrift (B : ℝ → V →L[ℝ] H) (a b M : ℝ) : Prop where
  continuous : ContinuousOn B (Icc a b)
  bound : ∀ t ∈ Icc a b, ‖B t‖ ≤ M

private theorem bulk_error {B : ℝ → V →L[ℝ] H} {w : ℝ → V} {d : ℝ → H}
    {q : Force H a b} {m M : ℝ} (hi : IsCompactOperator i) (hj : Function.Injective i)
    (h : Linear.Solution i B a b 0 q w d)
    (hB : BoundedDrift B a b M)
    (hq : ‖q‖ ≤ m^2 / 2) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ≤ 2 * Linear.weight a M b * m^2 := by
  have he := h.form_bound hi hj hB.continuous (Lp.memLp q) hB.bound ht
  rw [norm_zero,Lp.toLp_coeFn,max_eq_right (norm_nonneg _)] at he
  refine he.trans ((mul_le_mul_of_nonneg_left hq
    (mul_nonneg (by norm_num) (Linear.weight_pos _ _ _).le)).trans_eq ?_)
  ring

end Generic

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}
    {F : NavierStokes.Force n}

variable {B C : ℝ → D.VGraph →L[ℝ] D.Velocity} {u : ℝ → D.VGraph} {e l : ℝ → D.Velocity}
    {r : ℝ} {A : LinearFlow (V := D.VGraph) (H := D.Velocity) D.VEmbed a b} {R : Response A N}


set_option maxHeartbeats 600000

theorem Solver.quadratic_test (S : Solver R r) (hn : Realizes D hd N)
    (p q : Data D.VGraph D.Velocity a b) :
    ∀ᵐ t ∂timeMeasure a b, ∀ z : D.VGraph, ⟪D.VEmbed z,S.quadratic p q t⟫ =
      D.trilinear hd (S.velocity p t - S.velocity q t) (S.velocity p t - S.velocity q t) z := by
  let y := S.value p - S.value q
  have hh (t : ℝ) : A.velocity y t = S.velocity p t - S.velocity q t := by
    unfold y LinearFlow.velocity
    rw [map_sub]
    rfl
  filter_upwards [R.conv_eq y y,A.adjoint y] with t ht ha z
  unfold quadratic
  rw [ht,hn,ha,hh]

/-- The nonlinear change of velocity satisfies the linearized equation with
one additional quadratic source. Its size is uniform down to zero time. -/
structure Perturbation {D : Domain n} (hd : n = 2 ∨ n = 3)
    (B : ℝ → D.VGraph →L[ℝ] D.Velocity) (a b : ℝ) (z : D.VGraph)
    (f : ℝ → D.Velocity) (w : ℝ → D.VGraph) (d : ℝ → D.Velocity)
    (q : Force D.Velocity a b) (m : ℝ) : Prop where
  equation : Linear.Solution D.VEmbed B a b z (f - ⇑q) w d
  quadratic : ∀ᵐ t ∂timeMeasure a b, ∀ v : D.VGraph,
    ⟪D.VEmbed v,q t⟫ = D.trilinear hd (w t) (w t) v
  small : ‖q‖ ≤ m^2 / 2
  stable : ∀ t ∈ Icc a b, ‖w t‖ ≤ 4 * m

theorem Solver.perturb (S : Solver R r) (hn : Realizes D hd N)
    (hr : 1 ≤ r) (hf : Continuous F) {z : D.VGraph}
    (hx : ‖x‖ ≤ r) (hz : ‖x+z‖ ≤ r) (hb : ‖body D hf a b‖ ≤ r)
    (hB : Linearizes hd B (S.velocity (x,0)) a b) :
    let p := (x+z,body D hf a b)
    let q : Data D.VGraph D.Velocity a b := (x,0)
    Perturbation hd B a b z (Pressure.bodySlice D hf) (S.velocity p - S.velocity q)
      (S.rate p - S.rate q) (S.quadratic p q) (max ‖z‖ ‖body D hf a b‖) := by
  intro p q
  have hp : ‖p‖ ≤ r := max_le hz hb
  have hq : ‖q‖ ≤ r := max_le hx (norm_zero.trans_le ((norm_nonneg _).trans hx))
  have he : ‖p-q‖ = max ‖z‖ ‖body D hf a b‖ := by
    simp only [p,q,Prod.mk_sub_mk,add_sub_cancel_left,sub_zero,Prod.norm_def]
  have htest := S.quadratic_test hn p q
  refine ⟨(S.body_solution hf hz hb).difference (S.free_solution hx) hn hB htest,
    htest, ?_,fun t _ => ?_⟩
  · rw [← he]
    exact S.quadratic_le hr hp hq
  · rw [← he]
    exact S.velocity_stability hp hq t


variable {q : Force D.Velocity a b} {m M : ℝ}

theorem Perturbation.error (h : Perturbation hd B a b x f w d q m)
    (k : Linear.Solution D.VEmbed B a b x f u e) :
    Linear.Solution D.VEmbed B a b 0 q (u-w) (e-d) := by
  have hs := k.sub h.equation
  rwa [sub_self,sub_sub_cancel] at hs

theorem Perturbation.error_bound (h : Perturbation hd B a b x f w d q m)
    (k : Linear.Solution D.VEmbed B a b x f u e)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) B a b M)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t - u t‖ ≤ 2 * Linear.weight a M b * m^2 := by
  rw [norm_sub_rev]
  exact bulk_error (V := D.VGraph) (H := D.Velocity) (i := D.VEmbed) (q := q) (m := m) (M := M) (B := B) (w := u-w) (d := e-d)
    D.VEmbed_isCompactOperator D.VEmbed_injective (h.error k) hB h.small ht

end NavierStokes.Strong
