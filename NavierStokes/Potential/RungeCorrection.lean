module

public import NavierStokes.Pressure.Mass
import Mathlib.Tactic.Linarith

/-!
# Divergence correction with prescribed ball support

Use the two segment integrals of the spacetime divergence solver. A
density of sufficiently small radius consumes only the unused margin
between the support of the datum and the prescribed ball.
-/

@[expose] public section

open Set Filter MeasureTheory Metric Topology
open scoped Distributions ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Pressure

variable {d : ℕ} {c : Point d} {r s R : ℝ}

theorem solve_vanish {ρ : Point d → ℝ} {f : SpaceTime d → ℝ}
    (hρ : ∀ y ∉ closedBall c s, ρ y = 0)
    (hf : ∀ y ∉ closedBall c r, ∀ t, f (t,y) = 0)
    {z : SpaceTime d} (hz : z.2 ∉ closedBall c (r+s)) (i : Fin d) :
    solve c R ρ f i z = 0 := by
  have ht (p : Param d) (hp : p ∈ params c R) {a b : ℝ}
      (h : a+b = r+s) (ha : p.1 ∈ closedBall c a) :
      (z - p.2 • ((0 : ℝ),p.1-c)).2 ∉ closedBall c b := by
    intro hb
    apply hz
    rw [mem_closedBall,← h]
    let u := p.2 • (p.1-c)
    have hu : dist z.2 (z.2-u) ≤ a := by
      rw [dist_eq_norm, sub_sub_cancel, show u = p.2 • (p.1-c) from rfl, norm_smul, Real.norm_of_nonneg hp.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp.2.2).trans (mem_closedBall_iff_norm.mp ha)
    exact (dist_triangle _ _ _).trans (add_le_add hu (mem_closedBall.mp hb))
  have H (k : Param d → ℝ) (h : ∀ p ∈ params c R, k p = 0) :
      (∫ p in params c R, k p) = 0 := by
    rw [setIntegral_congr_fun (compact_params c R).measurableSet (g := fun _ => 0) h,integral_zero]
  change (∫ p in params c R, kernel c f (density ρ) i z p) -
    (∫ p in params c R, kernel c (density ρ) f i z p) = 0
  refine sub_eq_zero.mpr ((H _ ?_).trans (H _ ?_).symm)
  · intro p hp
    by_cases ha : p.1 ∈ closedBall c s
    · have hh : f (z - p.2 • ((0 : ℝ),p.1-c)) = 0 :=
        hf _ (ht p hp (add_comm _ _) ha) _
      simp only [kernel,term,hh,zero_mul,mul_zero]
    · simp [kernel,term,density,hρ _ ha]
  · intro p hp
    by_cases ha : p.1 ∈ closedBall c r
    · simp only [kernel,term,density,hρ _ (ht p hp rfl ha),zero_mul,mul_zero]
    · simp [kernel,term,hf _ ha]

theorem ball_correction {f : Point d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hr : 0 < R) (hs : tsupport f ⊆ ball c R) (hz : (∫ x, f x) = 0) :
    ∃ A : Point d → Point d, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧ tsupport A ⊆ ball c R ∧
      ∀ x, ∑ i, fderiv ℝ (fun y => A y i) x (axis i) = f x := by
  obtain ⟨p,hp,hmax⟩ := (hc.insert c).exists_isMaxOn (insert_nonempty _ _)
    ((continuous_id.dist (continuous_const (y := c))).continuousOn)
  let r := dist p c
  have hR : r < R := mem_ball.mp ((insert_subset (mem_ball_self hr) hs) hp)
  obtain ⟨s,hsp,hsl⟩ := exists_between (sub_pos.mpr hR)
  have hsr : r+s < R := by linarith
  have hsR : s < R := by linarith [show 0 ≤ r from dist_nonneg]
  obtain ⟨ρ,hρ⟩ := exists_density c hsp
  have hρs (y) (hy : y ∉ closedBall c s) : ρ y = 0 :=
    ρ.zero_on_compl fun h => hy (ball_subset_closedBall h)
  have hfs (y) (hy : y ∉ closedBall c r) (t : ℝ) : density f (t,y) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := f) (x := y) fun h =>
      hy (mem_closedBall.mpr (hmax (mem_insert_of_mem _ h)))
  let G := solve c R ρ (density f)
  let L := ContinuousLinearMap.inr ℝ ℝ (Point d)
  let A := fun x => ∑ i, G i (L x) • axis i
  have hG (i) : ContDiff ℝ ∞ (G i) := solve_smooth c R ρ.contDiff (density_smooth hf) i
  have hA : ContDiff ℝ ∞ A :=
    ContDiff.sum fun i _ => ((hG i).comp L.contDiff).smul contDiff_const
  have hS : tsupport A ⊆ closedBall c (r+s) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hh
    exact hx (Finset.sum_eq_zero fun i _ =>
      by rw [show G i (L x) = 0 from solve_vanish (R := R) (z := L x) hρs hfs hh i, zero_smul])
  refine ⟨A,hA,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hS,
    hS.trans (closedBall_subset_ball hsr),?_⟩
  intro x
  have hdiv := solve_div c R ρ.contDiff (density_smooth hf)
    (fun y hy => hρs y (fun h => hy (closedBall_subset_closedBall hsR.le h)))
    (fun y hy => hfs y (fun h => hy (closedBall_subset_closedBall hR.le h))) hρ (L x)
  rw [show sliceMass (density f) (L x).1 = 0 from hz, mul_zero, sub_zero] at hdiv
  refine Eq.trans ?_ hdiv
  unfold divergence
  apply Finset.sum_congr rfl
  intro i _
  have hcoord : (fun y => A y i) = G i ∘ L := by
    funext y
    change EuclideanSpace.proj i (∑ j, G j (L y) • axis j) = G i (L y)
    rw [map_sum]
    simp [axis,PiLp.single_apply]
  rw [hcoord,fderiv_comp x ((hG i).differentiable (by simp) _) L.differentiableAt,L.fderiv]
  rfl

end NavierStokes.Pressure
