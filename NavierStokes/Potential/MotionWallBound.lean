module

public import NavierStokes.Potential.MotionSlow

/-! # Passing from the synthesis error to the mixed wall norm -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {k : ℕ} {ρ t : ℝ}
  {U V : ℝ → Point d → Point d}

theorem ScalarFamily.traceWord_smooth {u : WallScalar d} (hu : D.ScalarFamily u)
    (l : List (Fin d)) : ContDiff ℝ ∞ (D.traceWord l u) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : High.Words d l.length =>
    ↥(frontier D.carrier) →ᵇ ℝ) (⟨l,Nat.le_refl _⟩ : High.Words d l.length)).contDiff.comp
      (hu.jets_smooth l.length)

theorem traceWord_sub {u v : WallScalar d} (hu : D.ScalarFamily u) (hv : D.ScalarFamily v)
    (l : List (Fin d)) : D.traceWord l (u-v) = D.traceWord l u - D.traceWord l v := by
  funext s
  apply BoundedContinuousFunction.ext
  intro x
  have hd : D.ScalarFamily (u-v) := hu.smooth.sub hv.smooth
  rw [Pi.sub_apply,sub_apply,traceWord_apply hd,traceWord_apply hu,
    traceWord_apply hv,Pi.sub_apply,sub_eq_add_neg,← neg_one_smul ℝ (v s),
    wallWord_add (g := (-1:ℝ) • v s) (hu.spatial s) ((hv.spatial s).const_smul (-1:ℝ)) l
      (frontier_subset_closure x.property),Pi.add_apply,
    wallWord_smul (hv.spatial s) _ l (frontier_subset_closure x.property),Pi.smul_apply,
    smul_eq_mul,neg_one_mul,sub_eq_add_neg]

private theorem eval_iterated {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {u : ℝ → E}
    (hu : ContDiff ℝ ∞ u) (m : ℕ) :
    iteratedDeriv m (L ∘ u) = L ∘ iteratedDeriv m u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    have he : deriv (L ∘ u) = L ∘ deriv u :=
      funext fun s => (L.hasFDerivAt.comp_hasDerivAt s
        (hu.differentiable (by simp) s).hasDerivAt).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ' (f := u),he,ih (Synthesis.smooth_deriv hu)]

theorem WallFamily.sub (hU : D.WallFamily U) (hV : D.WallFamily V) : D.WallFamily (U-V) :=
  fun i => (hU i).smooth.sub (hV i).smooth

theorem WallClose.timeBound (hU : D.WallFamily U) (hV : D.WallFamily V)
    (h : D.WallClose I k k ρ (fun i t x => U t x i) (fun i t x => V t x i))
    (ht : t ∈ I) : D.WallTimeBound k (U-V) t ρ := by
  intro i m l hl x hx
  let u : WallScalar d := fun s y => U s y i
  let v : WallScalar d := fun s y => V s y i
  have hu : D.ScalarFamily u := hU i
  have hv : D.ScalarFamily v := hV i
  have hd : D.ScalarFamily (u-v) := hu.smooth.sub hv.smooth
  let e : (↥(frontier D.carrier) →ᵇ ℝ) →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ ⟨x,hx⟩
  have he : (fun s => D.wallWord l (fun z => (U-V) s z i) x) = e ∘ D.traceWord l (u-v) :=
    funext fun s => (traceWord_apply hd l s ⟨x,hx⟩).symm
  rw [he,eval_iterated e (hd.traceWord_smooth l),Function.comp_apply,traceWord_sub hu hv,
    iteratedDeriv_sub ((hu.traceWord_smooth l).of_le (by simp)).contDiffAt
      ((hv.traceWord_smooth l).of_le (by simp)).contDiffAt]
  have hc := h i l (by omega) m (by omega) t ht
  rw [dist_eq_norm] at hc
  exact ((iteratedDeriv m (D.traceWord l u) t -
    iteratedDeriv m (D.traceWord l v) t).norm_coe_le_norm ⟨x,hx⟩).trans hc.le

end NavierStokes.Domain
