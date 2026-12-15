module

public import NavierStokes.Observability.UniformJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform jets of fixed coefficients and compact time families

The common bound is obtained before selecting a time slice. Hence
restriction, translation or time reversal of the background introduces
no dependence on the length of the chosen time interval.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {ι : Type*} {k : ℕ} {I : Set ℝ} {u : ℝ → Point d → ℝ}
    {K : ι → ℝ} {f : ι → Point d → ℝ}

theorem Regular.diff (hu : Regular I u) (i : Fin d) :
    Regular I (fun t => dir i (u t)) :=
  ⟨hu.isOpen,fun t ht x => (hu.spatial.smooth t ht x).clm_apply contDiffAt_const⟩

theorem Regular.diffs (hu : Regular I u) (l : List (Fin d)) :
    Regular I (fun t => dirs (u t) l) := by
  induction l with
  | nil => exact hu
  | cons i l ih => exact ih.diff i

theorem Regular.diff_time (hu : Regular I u) {t : ℝ} (ht : t ∈ I) (i : Fin d) (x : Point d) :
    HasDerivAt (fun s => dir i (u s) x) (dir i (dt u t) x) t := by
  have hg := hu.grad.time ht x
  have hd := hg.inner ℝ (hasDerivAt_const t (axis i))
  simp only [inner_zero_right,zero_add] at hd
  simp only [dir,← inner_gradient_left]
  rw [hu.grad_dt ht] at hd
  exact hd

theorem UniformCoeff.time (D : Domain d) (k : ℕ) (hu : Regular I u)
    {a b : ℝ} (hi : Icc a b ⊆ I) (τ : ι → ℝ) (hτ : ∀ i, τ i ∈ Icc a b) :
    UniformCoeff D k (fun i => u (τ i)) := by
  classical
  let L := Domain.High.Words d k
  have he (l : L) := (isCompact_Icc.prod D.compact_closure).exists_bound_of_continuousOn
    ((hu.diffs l.val).on_interval hi)
  choose C hC using he
  refine ⟨∑ l : L, |C l|,fun i => ⟨hu.slice (hi (hτ i)),?_⟩⟩
  intro l hl x hx
  have hb := hC ⟨l,hl⟩ (τ i,x) ⟨hτ i,subset_closure hx⟩
  rw [Real.norm_eq_abs] at hb
  exact hb.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |C l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (⟨l,hl⟩ : L))))

theorem UniformCoeff.fixed (D : Domain d) (k : ℕ) {g : Point d → ℝ}
    (hg : ContDiff ℝ ∞ g) : UniformCoeff D k (fun _ : ι => g) :=
  UniformCoeff.time D k (spatial_regular hg 2)
    (singleton_subset_iff.mpr midpoint |>.trans' (by rw [Icc_self]))
    (fun _ => 1) (fun _ => ⟨le_rfl,le_rfl⟩)

theorem lap_sum {p : Point d → ℝ} (hp : ContDiff ℝ ∞ p) (x : Point d) :
    lap p x = ∑ i, dir i (dir i p) x := by
  unfold lap div
  refine Finset.sum_congr rfl fun i _ => ?_
  change hess p x (axis i) (axis i) = _
  unfold dir
  rw [hess_eq hp,fderiv_clm_apply ((hp.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) x) (differentiableAt_const _),fderiv_fun_const]
  simp

theorem UniformJet.lap (h : UniformJet D (k+2) K f) :
    UniformJet D k K (fun a => Heat.lap (f a)) := by
  have he : (fun a => Heat.lap (f a)) = fun a x => ∑ i, dir i (dir i (f a)) x :=
    funext fun a => funext (lap_sum (h.smooth a))
  rw [he]
  exact UniformJet.sum _ (fun i => (h.diff i).diff i)

end NavierStokes.Observability.Heat
