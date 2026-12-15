# Distributional pressure across a time interface

This historical review covers `Equations/{Weak,RegularTimes,Restrict,Normal,Tracking}.lean` at `62a5eaf544556b87a3d44b57c32ea237f0707ee2`. The construction below separates the analytical argument from the independent Lean tests at that revision. The later [Join review](Join.md) records the completed interface proof.

## What can be matched

At $a<\tau<b$, suppose the two weakly continuous velocity traces agree in $L^2$. The required global pressure must have the original spatial gradient on each side. Exact equality of pressures can fail. With $u=f=0$, take $p_-=\exp(1/(\tau-t))$ and $p_+=0$. A unit-mass spatial test times $h((\tau-t)/\epsilon)$, for a nonnegative smooth unit-mass bump in $(1,2)$, yields at least $\epsilon e^{1/(2\epsilon)}$. No finite-order test seminorm on a compact set crossing the interface can bound this growth. Zero pressure works globally.

For unrestricted forces, even the momentum integral may fail. Taking $p_-=x_1\exp(1/(\tau-t))$ and $f=\nabla p_-$ on the left gives zero work at $u=0$ but a nonintegrable force across the interface. Zero and smooth forces in the four theorems avoid this problem.

## Elimination of the two pressures

For vector tests define
$$
A_X(t)=\sum_i\int_D(-u_i\partial_t X_i-\sum_j u_iu_j\partial_j X_i-u_i\Delta X_i-f_i X_i),\qquad R(X)=\int_a^b A_X(t)\,dt.
$$
The target identity is $R(X)=p(\operatorname{div}_x X)$. A second-order seminorm times $C_d\iint(|u|+|u|^2+|f|)$ bounds the residual. Spatial integration comes first. Continuity of the integrated expression in $(t,v)\in[a,b]\times L^2$ follows from uniform continuity of test derivatives and $\|v\otimes v-w\otimes w\|_1\le(\|v\|_2+\|w\|_2)\|v-w\|_2$. This avoids assumptions about joint measurability of representatives.

For spatially solenoidal $X$, choose $\chi_\epsilon=1-h((t-\tau)/\epsilon)$ with $h=1$ near zero and supported in $[-1,1]$. The restricted tests on either side yield
$$
0=\int\chi_\epsilon A_X-\int\chi_\epsilon'(t)\langle u(t),X(t)\rangle\,dt.
$$
The first term tends to $R(X)$. Subtract the interface pairing in the second since $\int\chi_\epsilon'=0$. Weak continuity controls the fixed test $X(\tau)$ because $\|\chi_\epsilon'\|_1$ remains bounded. Time Lipschitz continuity controls the difference by $C\int_{|t-\tau|\le\epsilon}\|u(t)\|_2\,dt\to0$.

## Recovering a continuous distribution

Fix a spatial unit-mass test $\rho_0$. Set $J(X,\beta)=\operatorname{div}_x X+\rho_0\beta(t)$ and $R'(X,\beta)=R(X)$. Spatial integration shows that $J=0$ forces $\beta=0$. Thus $\ker J\subseteq\ker R'$. The algebraic extension in `assemblePressure` becomes a distribution once each scalar test $\phi$ supported in $K\Subset(a,b)\times D$ has a preimage $w$ with
$$
|R'(w)|\le C_K N_2(\phi),\qquad N_2(\phi)=\max_{0\le j\le2}\sup_z\|D^j\phi(z)\|.
$$
No linear choice of preimages is necessary. On either subcylinder this fixes the gauge by subtracting $\rho_0\int\phi\,dx$.

For $f$ and a unit-mass kernel $\rho$ supported spatially in $B=\overline B(c,r)$, use
$$
X_i(t,x)=\int_{B\times[0,1]}(y-c)_i
[f(t,x-s(y-c))\rho(y)-\rho(x-s(y-c))f(t,y)]\,dy\,ds .
$$
Integration in $s$ gives $\operatorname{div}X=f-\rho\int f\,dx$. Extend both endpoint integrals to the whole space before reflecting $y\mapsto x+c-y$. Support stays within $\overline B(c,2r)$ and the original time support. Differentiation through order two gives bounds proportional to $r|B|N_2(\rho)N_2(f)$.

Choose $\overline B(x,4r_x)\subset D$ and normalized bumps $\rho_x$ with radii $r_x$. For nearby centers apply the formula in the larger doubled ball. By connectedness and addition this produces spatial fields $Y_j$ with divergence $\rho_j-\rho_0$. Cover the spatial projection of $K$ by finitely many half-radius balls and choose cutoffs $\chi_j$ equal to one there. The pieces $f_j=\chi_j\prod_{k<j}(1-\chi_k)\phi$ sum to $\phi$. Adding $Y_j\int f_j\,dx$ to each local field gives the common gauge and the desired compact-dependent bound.

## Restriction and restart

All 54 public names in the four auxiliary modules passed the standard three-axiom check. `RegularTimes` (27–98) gives almost-everywhere strong continuity and admissible energy restarts. `Restrict` (37–186) transposes test inclusion to restrict pressure and selects restarts on the same free path. `Normal` (26–102) proves normal membership almost everywhere, closure membership everywhere and vanishing of smooth controls outside the time window. `Tracking` (33–141) uses the projection onto $\overline V$. Its short-time conclusion assumes tracking and local free existence and approximates in $L^2$ at some positive time below a prescribed upper bound. Density deduced from tracking cannot be used to establish that tracking theorem.

## Historical independent checks

The following tests covered algebraic descent, smoothness, local divergence and support. The global estimates and assembly were separate obligations at this revision.

```lean
import NavierStokes.Equations.Tracking
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open NavierStokes TopologicalSpace
open NavierStokes.Domain
open Set Filter MeasureTheory
open scoped Topology ContDiff Distributions RealInnerProductSpace
theorem assemblePressure {d : ℕ} {D : Domain d} {a b : ℝ}
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (J : W →ₗ[ℝ] (SpaceTime d → ℝ)) (R : W →ₗ[ℝ] ℝ) (hker : J.ker ≤ R.ker)
    (hloc : ∀ (K : Compacts (SpaceTime d)), (K : Set (SpaceTime d)) ⊆ D.cylinder a b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓_{K}(SpaceTime d, ℝ), ∃ w : W, J w = ⇑φ ∧
        ‖R w‖ ≤ C * ContDiffMapSupportedIn.supSeminorm ℝ (SpaceTime d) ℝ ⊤ K 2 φ) :
    ∃ p : D.Pressure a b, ∀ (w : W) (φ : D.Test a b), J w = ⇑φ → p φ = R w := by
  let Q := (J.ker.liftQ R hker).comp J.quotKerEquivRange.symm.toLinearMap
  obtain ⟨P,hP⟩ := Q.exists_extend
  have rep (w : W) : P (J w) = R w := by
    have h := LinearMap.congr_fun hP (⟨J w, J.mem_range_self w⟩ : J.range)
    change P (J w) = (J.ker.liftQ R hker)
      (J.quotKerEquivRange.symm ⟨J w,J.mem_range_self w⟩) at h
    rw [J.quotKerEquivRange_symm_apply_image] at h
    exact h
  let A : D.Test a b →ₗ[ℝ] ℝ := {
    toFun := fun φ => P ⇑φ
    map_add' := fun φ ψ => map_add P ⇑φ ⇑ψ
    map_smul' := fun c φ => map_smul P c ⇑φ }
  have hc : Continuous A := by
    rw [TestFunction.continuous_iff_continuous_comp]
    intro K hK
    obtain ⟨C,hC,h⟩ := hloc K hK
    let T : 𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] ℝ :=
      ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ (fun φ => P ⇑φ)
        (fun φ ψ => map_add P ⇑φ ⇑ψ) (fun c φ => map_smul P c ⇑φ)
        ⟨Finset.Iic 2, C, hC, fun φ => by
          obtain ⟨w,hw,hb⟩ := h φ
          rw [← hw, rep]
          exact hb⟩
    exact T.continuous
  refine ⟨⟨A,hc⟩, ?_⟩
  intro w φ he
  change P ⇑φ = R w
  rw [← he, rep]
#print axioms assemblePressure

open Metric
variable {d : ℕ}
theorem axis_sum (v : Point d) :
    ∑ i : Fin d, v i • ((0 : ℝ), axis i) = ((0 : ℝ), v) := by
  apply Prod.ext
  · simp [Prod.fst_sum]
  · rw [Prod.snd_sum]
    apply PiLp.ext
    intro i
    change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) (∑ j, (v j • ((0 : ℝ), axis j)).2) = _
    rw [map_sum]
    simp [axis, EuclideanSpace.single, PiLp.single_apply]
theorem ftc_compact {ψ : SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z v : SpaceTime d) :
    (∫ s in Icc (0:ℝ) 1, fderiv ℝ ψ (z - s • v) v) = ψ z - ψ (z - v) := by
  have hd (s : ℝ) : HasDerivAt (fun t => ψ (z - t • v)) (-(fderiv ℝ ψ (z - s • v) v)) s := by
    have h := ((hasDerivAt_id' s).smul_const v).const_sub z
    rw [one_smul] at h
    simpa only [Function.comp_def, map_neg] using
      (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h
  have hc := hψ.continuous_fderiv (by simp)
  have hc' : Continuous (fun s : ℝ => -(fderiv ℝ ψ (z - s • v) v)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc'.intervalIntegrable 0 1 (μ := volume))
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc,
    integral_neg, one_smul, zero_smul, sub_zero] at h
  exact neg_eq_iff_eq_neg.mp h |>.trans (neg_sub _ _)

theorem deriv_average {K : Set (Point d × ℝ)} (hk : IsCompact K)
    {F : SpaceTime d → Point d × ℝ → ℝ} (hF : ContDiff ℝ ∞ F.uncurry) (z v : SpaceTime d) :
    fderiv ℝ (fun x => ∫ a in K, F x a) z v =
      ∫ a in K, fderiv ℝ (fun x => F x a) z v := by
  have hF' : ContDiffOn ℝ 1 F.uncurry (univ ×ˢ K) :=
    (hF.of_le (by simp)).contDiffOn
  have hc : ContinuousOn (fun a => fderiv ℝ (fun x => F x a) z) K :=
    ContinuousOn.uncurry_left (f := fun zz a => fderiv ℝ (fun x => F x a) zz) z (mem_univ _) (hF'.fderiv_left (n := 0) isOpen_univ).continuousOn
  have h := hasFDerivAt_integral_of_contDiffOn (x₀ := z) univ_mem hk
    (hk.measure_lt_top (μ := volume)).ne Subset.rfl hF'
  rw [h.fderiv, ContinuousLinearMap.integral_apply (hc.integrableOn_compact hk)]

noncomputable def liftVia (c : Point d) (r : ℝ) (ψ : SpaceTime d × Point d → ℝ)
    (i : Fin d) (z : SpaceTime d) : ℝ :=
  ∫ q in (closedBall c r ×ˢ Icc (0:ℝ) 1),
    (q.1 - c) i * ψ (z - q.2 • ((0:ℝ), q.1 - c), q.1)
theorem smooth_liftVia (c : Point d) (r : ℝ) {ψ : SpaceTime d × Point d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) : ContDiff ℝ ∞ (liftVia c r ψ i) := by
  let K : Set (Point d × ℝ) := closedBall c r ×ˢ Icc 0 1
  have hk : IsCompact K := (isCompact_closedBall c r).prod isCompact_Icc
  apply ContDiff.parametric_integral (n := ⊤) hk (Subset.rfl)
    (hk.measure_lt_top (μ := volume)).ne
  unfold Function.uncurry
  fun_prop

theorem liftVia_div (c : Point d) (r : ℝ) {ψ : SpaceTime d × Point d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (z : SpaceTime d) :
    ∑ i : Fin d, fderiv ℝ (liftVia c r ψ i) z ((0:ℝ),axis i) =
      ∫ y in closedBall c r, (ψ (z,y) - ψ (z - ((0 : ℝ), y - c),y)) := by
  let K : Set (Point d × ℝ) := closedBall c r ×ˢ Icc 0 1
  have hk : IsCompact K := (isCompact_closedBall c r).prod isCompact_Icc
  let P (y : Point d) (w : SpaceTime d) := ψ (w,y)
  have hp (y : Point d) : ContDiff ℝ ∞ (P y) := by unfold P; fun_prop
  let v (y : Point d) := ((0 : ℝ), y - c)
  let A (q : Point d × ℝ) := fderiv ℝ (P q.1) (z - q.2 • v q.1)
  have hc : Continuous A := by
    have hs : ContDiffOn ℝ 1 (Function.uncurry (fun w y => ψ (w,y)))
        (univ ×ˢ univ) := (hψ.of_le (by simp)).contDiffOn
    have he := (hs.fderiv_left (n := 0) isOpen_univ).continuousOn
    rw [univ_prod_univ, continuousOn_univ] at he
    exact he.comp (show Continuous (fun q : Point d × ℝ => (z - q.2 • v q.1,q.1)) from by
      unfold v; fun_prop)
  let G (i : Fin d) (q : Point d × ℝ) := (q.1 - c) i * A q ((0:ℝ),axis i)
  have hg (i : Fin d) : Continuous (G i) := by unfold G; fun_prop
  have hd (i : Fin d) : fderiv ℝ (liftVia c r ψ i) z ((0:ℝ),axis i) = ∫ q in K, G i q := by
    let F (w : SpaceTime d) (q : Point d × ℝ) := (q.1 - c) i * P q.1 (w - q.2 • v q.1)
    have hf : ContDiff ℝ ∞ F.uncurry := by unfold Function.uncurry F P v; fun_prop
    refine (deriv_average hk hf z _).trans ?_
    apply integral_congr_ae
    filter_upwards with q
    have he := ((hp q.1).differentiable (by simp) (z - q.2 • v q.1)).hasFDerivAt
    have ht := (he.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (q.2 • v q.1))).const_mul
      ((q.1 - c) i)
    exact congrArg (fun L : SpaceTime d →L[ℝ] ℝ => L ((0:ℝ),axis i)) ht.fderiv
  simp_rw [hd]
  rw [← integral_finsetSum _ (fun i _ => (hg i).continuousOn.integrableOn_compact hk)]
  have he (q : Point d × ℝ) : (∑ i, G i q) = A q (v q.1) := by
    unfold G v
    rw [← axis_sum (q.1 - c), map_sum]
    simp only [map_smul, smul_eq_mul]
  simp_rw [he]
  have hh : Continuous (fun q => A q (v q.1)) := by unfold v; fun_prop
  refine (setIntegral_prod (μ := volume) (ν := volume) _ (hh.continuousOn.integrableOn_compact hk)).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  exact ftc_compact (hp y) z (v y)

noncomputable def paired (ρ : Point d → ℝ) (φ : SpaceTime d → ℝ)
    (p : SpaceTime d × Point d) : ℝ := φ p.1 * ρ p.2 - ρ p.1.2 * φ (p.1.1,p.2)
theorem paired_smooth {ρ : Point d → ℝ} {φ : SpaceTime d → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (paired ρ φ) := by unfold paired; fun_prop

theorem reflection_cancel (c : Point d) (r : ℝ) {ρ : Point d → ℝ} {φ : SpaceTime d → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ y ∉ closedBall c r, ρ y = 0) (hf : ∀ t y, y ∉ closedBall c r → φ (t,y) = 0)
    (z : SpaceTime d) :
    (∫ y in closedBall c r, paired ρ φ (z - (0, y - c), y)) = 0 := by
  let A (y : Point d) := φ (z.1, z.2 + c - y) * ρ y
  let B (y : Point d) := ρ (z.2 + c - y) * φ (z.1, y)
  have hc : Continuous A := by unfold A; fun_prop
  have hd : Continuous B := by unfold B; fun_prop
  have ha (y : Point d) (hy : y ∉ closedBall c r) : A y = 0 := by simp [A, hr y hy]
  have hb (y : Point d) (hy : y ∉ closedBall c r) : B y = 0 := by simp [B, hf z.1 y hy]
  have he (y : Point d) : paired ρ φ (z - (0,y - c), y) = A y - B y := by
    have heq : z.2 - (y - c) = z.2 + c - y := by abel
    have heq' : z - ((0 : ℝ), y - c) = (z.1, z.2 + c - y) :=
      Prod.ext (sub_zero _) heq
    rw [heq']
    rfl
  have he' : B = fun y => A (z.2 + c - y) := by
    funext y
    simp [A,B,mul_comm]
  simp_rw [he]
  rw [integral_sub (hc.continuousOn.integrableOn_compact (isCompact_closedBall c r))
    (hd.continuousOn.integrableOn_compact (isCompact_closedBall c r)),
    setIntegral_eq_integral_of_forall_compl_eq_zero ha,
    setIntegral_eq_integral_of_forall_compl_eq_zero hb, he', integral_sub_left_eq_self, sub_self]

theorem local_div (c : Point d) (r : ℝ) {ρ : Point d → ℝ} {φ : SpaceTime d → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ y ∉ closedBall c r, ρ y = 0) (hf : ∀ t y, y ∉ closedBall c r → φ (t,y) = 0)
    (h1 : (∫ y, ρ y) = 1) (z : SpaceTime d) :
    ∑ i : Fin d, fderiv ℝ (liftVia c r (paired ρ φ) i) z ((0:ℝ),axis i) =
      φ z - ρ z.2 * ∫ y, φ (z.1,y) := by
  have hc : Continuous (fun y => paired ρ φ (z,y)) := by unfold paired; fun_prop
  have hd : Continuous (fun y => paired ρ φ (z - (0,y - c),y)) := by unfold paired; fun_prop
  have ha : Continuous (fun y => φ z * ρ y) := by fun_prop
  have hb : Continuous (fun y => ρ z.2 * φ (z.1,y)) := by fun_prop
  have hk := isCompact_closedBall c r
  rw [liftVia_div c r (paired_smooth hρ hφ) z,
    integral_sub (hc.continuousOn.integrableOn_compact hk) (hd.continuousOn.integrableOn_compact hk),
    reflection_cancel c r hρ hφ hr hf z, sub_zero]
  unfold paired
  rw [integral_sub (ha.continuousOn.integrableOn_compact hk) (hb.continuousOn.integrableOn_compact hk),
    integral_const_mul, integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero hr,
    setIntegral_eq_integral_of_forall_compl_eq_zero (hf z.1), h1, mul_one]
#print axioms smooth_liftVia
#print axioms local_div

theorem local_zero (c : Point d) (r : ℝ) {ρ : Point d → ℝ} {φ : SpaceTime d → ℝ}
    (hr : ∀ y ∉ closedBall c r, ρ y = 0) (hf : ∀ t y, y ∉ closedBall c r → φ (t,y) = 0)
    (i : Fin d) (z : SpaceTime d)
    (hz : z.2 ∉ closedBall c (2*r) ∨ ∀ x, φ (z.1,x) = 0) :
    liftVia c r (paired ρ φ) i z = 0 := by
  have hk : IsCompact (closedBall c r ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall c r).prod isCompact_Icc
  unfold liftVia
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro q hq
  change (q.1 - c) i * (φ (z.1 - q.2 * 0, z.2 - q.2 • (q.1 - c)) * ρ q.1 -
    ρ (z.2 - q.2 • (q.1 - c)) * φ (z.1 - q.2 * 0,q.1)) = 0
  rw [mul_zero, sub_zero]
  rcases hz with hz | hz
  · have ho : z.2 - q.2 • (q.1 - c) ∉ closedBall c r := by
      intro h
      apply hz
      rw [mem_closedBall, two_mul]
      refine (dist_triangle _ (z.2 - q.2 • (q.1 - c)) _).trans
        (add_le_add ?_ (mem_closedBall.mp h))
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hq.2.1, ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg hq.2.2).trans (mem_closedBall.mp hq.1)
    simp [hf _ _ ho, hr _ ho]
  · simp [hz]
#print axioms local_zero

```
