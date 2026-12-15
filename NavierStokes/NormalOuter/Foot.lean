module

public import NavierStokes.NormalWave.Jets
public import NavierStokes.Layers.SmallTravel

/-! # The normal first difference gains the depth at every slow time derivative -/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {k : ℕ} {t B : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : SpaceTime d → E}
  {x : Point d}

theorem foot_value (T : D.TubeWidth)
    (hX : ContDiff ℝ ∞ X) (hB : ∀ y ∈ closure D.carrier, JetBound (k+1) X (t,y) B)
    (hx : x ∈ D.carrier) (hcore : x ∈ T.core) :
    ‖X (t,x) - X (t,T.foot x)‖ ≤ B * T.depth x := by
  let s : T.Sample univ := ⟨1,t,x,zero_lt_one,le_rfl,mem_univ _,hx,hcore⟩
  let g (r : ℝ) : SpaceTime d := (t,D.tubePoint r (T.foot x))
  have hg (r) : HasDerivAt g (0,T.inward x) r :=
    (hasDerivAt_const r t).prodMk (D.tubePoint_deriv _ _)
  have hd (r) : HasDerivAt (X ∘ g) (fderiv ℝ X (g r) (0,T.inward x)) r :=
    (hX.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (hg r)
  have hh r (hr : r ∈ Icc 0 (T.depth x)) : ‖deriv (X ∘ g) r‖ ≤ B := by
    rw [(hd r).deriv]
    exact (jet_part hX.contDiffAt (v := (0,T.inward x))
      (by simp [Prod.norm_def,T.inward_norm (T.core_subset hcore)]) (hB _ (s.segment hr).2)).base
  have hp := (T.depth_pos (T.core_subset hcore) hx).le
  have h := (convex_Icc (0:ℝ) (T.depth x)).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hd r).differentiableAt) hh (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp)
  simpa only [Function.comp_apply,g,T.tubePoint_coords (T.core_subset hcore),D.tubePoint_zero,
    sub_zero,Real.norm_of_nonneg hp] using h

theorem foot_gap (T : D.TubeWidth)
    (hX : ContDiff ℝ ∞ X) (hB : ∀ y ∈ closure D.carrier, JetBound (k+1) X (t,y) B)
    (hx : x ∈ D.carrier) (hcore : x ∈ T.core) :
    JetBound k (fun u => X (u,x) - X (u,T.foot x)) t (B * T.depth x) := by
  induction k generalizing X with
  | zero => exact JetBound.zero (foot_value T hX hB hx hcore)
  | succ k ih =>
    intro j hj
    cases j with
    | zero => simpa using foot_value T hX hB hx hcore
    | succ j =>
      let Y := fun z => fderiv ℝ X z (1,0)
      have hy : ContDiff ℝ ∞ Y :=
        (hX.fderiv_right (by simp)).clm_apply contDiff_const
      have hd (y : Point d) (u : ℝ) : HasDerivAt (fun r => X (r,y)) (Y (u,y)) u :=
        (hX.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id' u).prodMk (hasDerivAt_const u y))
      have he : deriv (fun u => X (u,x) - X (u,T.foot x)) =
          fun u => Y (u,x) - Y (u,T.foot x) :=
        funext fun u => ((hd x u).sub (hd (T.foot x) u)).deriv
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ',he,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact ih hy (fun y hh => jet_part hX.contDiffAt (by simp [Prod.norm_def])
        (hB y hh)) j (Nat.le_of_succ_le_succ hj)

end NavierStokes.NormalOuter
