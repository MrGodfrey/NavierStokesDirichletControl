module

public import NavierStokes.Stokes.FiniteWords

/-! # Repeated parameter differentiation of weighted composition by a wall motion -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter NavierStokes.Stress
open scoped ContDiff Topology

namespace NavierStokes.Domain.Motion

open High

variable {d : ℕ} {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (M : D.Motion P)

structure Weight (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (d : ℕ) where
  val : P → Point d → ℝ
  smooth : ContDiff ℝ ∞ val.uncurry

def Weight.diff (a : Weight P d) (v : P) : Weight P d where
  val p x := fderiv ℝ (fun q => a.val q x) p v
  smooth := (Pressure.param_deriv_smooth a.smooth).clm_apply contDiff_const

def chainWeight (a : Weight P d) (v : P) (j : Fin d) : Weight P d where
  val p x := a.val p x * (fderiv ℝ (fun q => M.phi q x) p v) j
  smooth := a.smooth.mul (contDiff_euclidean.mp
    ((Pressure.param_deriv_smooth M.smooth).clm_apply (contDiff_const (c := v))) j)

theorem weight_smooth (a : Weight P d) (g : Coeff d) :
    ContDiff ℝ ∞ (Function.uncurry (fun p x => a.val p x * g.val (M.phi p x))) :=
  a.smooth.mul ((Smooth.regular g).comp M.smooth)

def weighted (a : Weight P d) (g : Coeff d) (p : P) : D.Bulk ℝ :=
  D.family (M.weight_smooth a g) p

theorem weighted_smooth (a : Weight P d) (g : Coeff d) :
    ContDiff ℝ ∞ (M.weighted a g) := D.family_smooth _

theorem weighted_ae (a : Weight P d) (g : Coeff d) (p : P) :
    ⇑(M.weighted a g p) =ᵐ[D.bulk] fun x => a.val p x * g.val (M.phi p x) :=
  D.family_ae _ _

theorem weighted_zero (a : Weight P d) (g : Coeff d) :
    ⇑(M.weighted a g 0) =ᵐ[D.bulk] fun x => a.val 0 x * g.val x := by
  simpa only [M.zero] using M.weighted_ae a g 0

theorem weighted_derivative (a : Weight P d) (g : Coeff d) (p v : P) :
    fderiv ℝ (M.weighted a g) p v =
      M.weighted (a.diff v) g p + ∑ j, M.weighted (M.chainWeight a v j) (Smooth.D (axis j) g) p := by
  apply Lp.ext
  refine (D.family_deriv (M.weight_smooth a g) p v).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  let f := fun j => M.weighted (M.chainWeight a v j) (Smooth.D (axis j) g) p
  filter_upwards [M.weighted_ae (a.diff v) g p,Lp.coeFn_fun_finsetSum Finset.univ f,
    eventually_all.mpr (fun j => M.weighted_ae (M.chainWeight a v j) (Smooth.D (axis j) g) p)]
    with x hx hs he
  let B := fun q => M.phi q x
  let L := fderiv ℝ g.val (B p)
  let w := fderiv ℝ B p v
  have ha : ContDiff ℝ ∞ (fun q => a.val q x) := a.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hb : ContDiff ℝ ∞ B := M.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hd := hb.differentiable (by simp) p
  have hg := (Smooth.regular g).differentiable (by simp) (B p)
  change fderiv ℝ (fun q => a.val q x * (g.val ∘ B) q) p v =
    M.weighted (a.diff v) g p x + (∑ j, f j) x
  rw [hx,hs,fderiv_fun_mul (ha.differentiable (by simp) p) (hg.comp p hd),
    fderiv_comp p hg hd,add_apply,smul_apply,smul_apply,ContinuousLinearMap.comp_apply]
  change a.val p x * L w + g.val (B p) * fderiv ℝ (fun q => a.val q x) p v = _
  rw [add_comm,mul_comm (g.val (B p))]
  congr 1
  conv_lhs => rw [← sum_axis w,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [he j,map_smul,smul_eq_mul,← mul_assoc]
  rfl

theorem weighted_tendsto (a : Weight P d) {k : ℕ} {g : ℕ → Coeff d}
    (h : D.WordLimit k g) : ∃ z, Tendsto (fun m => M.weighted a (g m) 0) atTop (𝓝 z) := by
  obtain ⟨b,u,hb,he⟩ := h.base
  refine ⟨_,(((D.mulFamily a.smooth 0).continuous.tendsto _).comp hb).congr' ?_⟩
  refine Eventually.of_forall fun m => Lp.ext ?_
  refine (D.mulFamily_ae a.smooth 0 (b m)).trans (EventuallyEq.trans ?_
    (M.weighted_zero a (g m)).symm)
  filter_upwards [he m] with x hx
  rw [hx]

end NavierStokes.Domain.Motion
