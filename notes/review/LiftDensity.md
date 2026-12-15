# Trace switching, boundary density and the underlying spaces

At `52cb0998599bbb9eb0d948db987aac7439cf0445`, [BoundaryDensity](../../NavierStokes/Equations/BoundaryDensity.lean) reduced Theorem 1.2 to tracking, local free existence, concatenation and `RampSolutions`. This review checked the reduction and the estimates needed for its last input. The subsequent [implication proof](BoundaryImplication.md) supplies these inputs.

The 12 modules were `Spaces/{TraceMeasure,TraceLine,TraceBound,Translation,Poincare,Rellich,Variation}`, `Control/{HoldWork,Lift,SwitchEquation}` and `Equations/{BoundaryDensity,Forcing}`. All sources matched the commit. A single-threaded check of existing objects reported only `propext`, `Classical.choice` and `Quot.sound` on 91 named declarations.

## Energy of one continuous lift

For [the paper](../../paper/main.tex), lines 1960–2000 and 2010–2098, take $v\in V$, $y\in V_{\Gamma,n}$, $h>0$, $0<s\le1$ and $T=h+s$. Let $\lambda=\min(t/h,1)$, $b=(1-\lambda)v+\lambda y$ and $w=u-b$. Let $z$ represent $w$ almost everywhere in the graph space. Write
$$
E(t)=\|w(t)\|_2^2,\quad M=\sup_{[0,T]}E,\quad
G(t)=\int_0^t\|\nabla w\|_2^2,\quad Z(t)=\int_0^t\|z\|_V^2.
$$
Then $Z(t)\le G(t)+tM$ without attainment of $M$. The lift is continuous at $h$, so its weak derivative $h^{-1}(y-v)\mathbf1_{(0,h)}$ has no atomic part. For each fixed positive $h$ it is square-integrable.

For solenoidal $a\in H^1$ the residual
$$
F_a(\varphi)=-\int\nabla a:\nabla\varphi+\int(a\otimes a):\nabla\varphi
$$
has $V'$ norm bounded by $c_D(\|a\|_{H^1}+\|a\|_{H^1}^2)$ in dimensions two and three. Only its values at regular targets are needed. In the Galerkin energy calculation $b$ may have nonzero normal trace because $w$ vanishes on the boundary. With $\mathfrak b$ the convection form, put
$$
D(t)=\int_0^t|\mathfrak b(w,b,w)|,\quad
R(t)=\int_0^{\min(t,h)}|F_b(z)|,\quad
P(t)=\int_0^{\min(t,h)}|\langle b_t,w\rangle|.
$$
The required physical inequality is
$$
E(t)+2G(t)\le2D(t)+2R(t)+2P(t)+2\int_{(h,t]}|F_y(z)|.
$$
The last interval is empty when $t\le h$.

Set $K=\|v\|_{H^1}+\|y\|_{H^1}$, $J=\|y\|_{H^1}$, $L=h(1+K^4)+s(1+J^4)$ and $p=\|P_{\overline V}(v-y)\|_2$. In three dimensions the interpolation estimate for $\|w\|_4^2$ uses powers $1/2$ and $3/2$ of the mass and gradient norms. In two dimensions both powers are one. Young's inequality, with coefficient $1/8$ before doubling, yields $2D\le G/4+C_0LM$. The ramp satisfies $2R\le Z/4+Ch(K+K^2)^2$ for $C\ge2$, and the projection pairing gives $P\le p\sqrt M$. Substituting $G\ge Z-tM$ and $t\le L$ leaves $E+3Z/2$ on the left of `RawEnergy`, increasing $C_0$ by two.

The separate `Growth` estimate needs energy inequalities from almost every starting time. Dropping dissipation gives the integrable majorant $2|\mathfrak b(w,b,w)|+2|F_b(z)|+2|\langle b_t,w\rangle|$. Weak continuity then gives strong continuity almost everywhere. Estimates from time zero alone do not imply this. Existence must hold for each fixed $h,s$ before imposing a small integrated drift bound to select a stopping time.

## Dual approximation and quantifiers

The full graph-space embedding $i:V_{\mathrm{graph}}\to L^2$ is injective. Thus $\overline{\operatorname{ran} i^*}=(\ker i)^\perp$ gives $f\in L^2$ with $\|F-i^*f\|_{V'}<\xi$. Replacing it by $P_{\overline V}f$ gives a load in $H$ with identical action on $V$, using only $\overline V\subseteq H$. In `HoldWork` the remaining term satisfies
$$
2\int_{(h,t]}|F_y(z)|\le Z(t)/2+2s\xi^2+2s\|f\|_2\sqrt M.
$$
This leaves a full $Z(t)$ and permits $C_P=1$ in the graph norm. A good time in the second half of the hold has both strong continuity and strict $H^1$ error. Membership of the difference in $V$ is established before evaluating its norm. Choose $\xi,f,s,\rho$ before choosing $K,h$ for each incoming $v$. This covers the special case needed for Theorem 1.2, with $v\in V$ and $y\in V_{\Gamma,n}$.

The reduction reaches an intermediate $V$ state in $a<T/2$, switches in $b<T/2$, then determines the initial duration $T-a-b>0$ for reaching rest. Targets in $V_{\Gamma,n}$ are retained directly. Density derived from 1.1 is admissible here but would be circular in its own proof. The earlier `InteriorTracking.local_free` also used 1.3 to get local existence from a control-free initial interval. [Galerkin existence](LerayExistence.md) removes this dependency.

## Scope of the spatial estimates

- `TraceMeasure` compares the boundary and interior chart measures in the needed directions. The inward line estimate in `TraceLine` has constant $(2+8r^2)/r$. `TraceBound` first applies to smooth ambient functions. Passing to graph closure requires $\|Df\|_{\rm op}^2\le\sum_i|Df(e_i)|^2$. Existence for all weak $H^1$ fields requires smooth approximation. The scalar normal trace also needs a smooth normal extension and Green's formula for total flux.
- `Translation` proves the translation estimate for zero extensions, first for compactly supported smooth functions. Taking the translation length down to the diameter gives $\|w\|_2\le\operatorname{diam}(D)\|\nabla w\|_2$ on $H^1_0$ in positive dimension.
- `Rellich` uses finitely many ball integrals to prove compactness of $V_{\mathrm{graph}}\hookrightarrow L^2$. It does not evaluate arbitrary $L^2$ representatives at points. Compactness in time and for nonzero trace spaces are separate matters. With strong $L^2_tL^2_x$ convergence and an $L^2_tH^1_x$ bound, interpolation gives the strong $L^2_tL^4_x$ convergence needed for mixed terms.

## Historical Lean checks

In this code `u` denotes the correction $w$. The premises `physical`, `hramp` and `hwork` identify exactly which estimates the construction must supply.

```lean
import NavierStokes.Equations.BoundaryDensity
import NavierStokes.Equations.Forcing
import NavierStokes.Spaces.Rellich
import NavierStokes.Spaces.TraceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open NavierStokes NavierStokes.Domain
open Set MeasureTheory
variable {d : ℕ} {D : Domain d}

open scoped RealInnerProductSpace

theorem growthUpper {u : D.Path} {T : ℝ} (hg : Growth u T) :
    BddAbove ((fun t => ‖u t‖^2) '' Icc 0 T) := by
  obtain ⟨q,hq,hi,_⟩ := hg
  refine ⟨‖u 0‖^2 + ∫ r in Ioo 0 T, ‖q r‖, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  refine (hi t ht).trans (add_le_add le_rfl ?_)
  rw [integral_Ioc_eq_integral_Ioo]
  refine (le_trans (le_abs_self _) (norm_integral_le_integral_norm q)).trans ?_
  exact setIntegral_mono_set hq.norm (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ hx => Ioo_subset_Ioo le_rfl ht.2 hx)

theorem graphUpper {z : ℝ → D.VGraph} {u : D.Path} {T M : ℝ}
    (hz : MemLp z 2 (timeMeasure 0 T))
    (hu : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (z t) = u t)
    (hM : IsLUB ((fun t => ‖u t‖^2) '' Icc 0 T) M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ r in Ioc 0 t, ‖z r‖^2) ≤
      (∫ r in Ioc 0 t, ‖(z r).val.snd‖^2) + t*M := by
  let G := (WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))).comp D.VGraph.subtypeL
  have hm := timeMeasure_mono (show (0:ℝ) ≤ 0 from le_rfl) ht.2
  have hs : MemLp (fun r => G (z r)) 2 (timeMeasure 0 t) :=
    (hz.mono_measure hm).of_le (G.continuous.comp_aestronglyMeasurable
      (hz.mono_measure hm).aestronglyMeasurable)
      (ae_of_all _ fun _ => WithLp.norm_snd_le _ _)
  have h1 : IntegrableOn (fun r => ‖z r‖^2) (Ioo 0 t) := (hz.mono_measure hm).norm.integrable_sq
  have h2 : IntegrableOn (fun r => ‖(z r).val.snd‖^2) (Ioo 0 t) := hs.norm.integrable_sq
  have h3 : IntegrableOn (fun _ : ℝ => M) (Ioo 0 t) := integrableOn_const measure_Ioo_lt_top.ne
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  have e : (∫ _r in Ioo 0 t, M) = t*M := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le ht.1, sub_zero, smul_eq_mul]
  rw [← e, ← integral_add h2 h3]
  apply setIntegral_mono_ae_restrict h1 (h2.add h3)
  filter_upwards [ae_mono hm hu, ae_restrict_mem measurableSet_Ioo] with r hr hr'
  have hb : ‖u r‖^2 ≤ M := hM.1 ⟨r,⟨hr'.1.le,hr'.2.le.trans ht.2⟩,rfl⟩
  change ‖(z r).val‖^2 ≤ ‖(z r).val.snd‖^2 + M
  rw [WithLp.prod_norm_sq_eq_of_L2, add_comm, ← D.VEmbed_apply, hr]
  exact add_le_add le_rfl hb

theorem rawOfPhysical {u : D.Path} {z : ℝ → D.VGraph} {h s K J C C₀ p : ℝ}
    {F : D.VDual} {drift ramp timeWork : ℝ → ℝ}
    (hh : 0 ≤ h) (hs : 0 ≤ s)
    (hg : Growth u (h+s)) (hz : MemLp z 2 (timeMeasure 0 (h+s)))
    (hu : ∀ᵐ t ∂timeMeasure 0 (h+s), D.VEmbed (z t) = u t)
    (physical : ∀ t ∈ Icc 0 (h+s),
      ‖u t‖^2 + 2 * (∫ r in Ioc 0 t, ‖(z r).val.snd‖^2) ≤
        2 * drift t + 2 * ramp t + 2 * timeWork t + 2 * (∫ r in Ioc h t, |F (z r)|))
    (hramp : ∀ t ∈ Icc 0 (h+s), 2 * ramp t ≤
      (1/4) * (∫ r in Ioc 0 t, ‖z r‖^2) + C * (h * (K+K^2)^2))
    (hwork : ∀ M, IsLUB ((fun t => ‖u t‖^2) '' Icc 0 (h+s)) M →
      ∀ t ∈ Icc 0 (h+s), timeWork t ≤ p * Real.sqrt M ∧
        2 * drift t ≤ (1/4) * (∫ r in Ioc 0 t, ‖(z r).val.snd‖^2) +
          C₀ * (h * (1+K^4) + s * (1+J^4)) * M) :
    RawEnergy F h s ((C₀+2) * (h * (1+K^4) + s * (1+J^4)))
      (C * (h * (K+K^2)^2)) p z (fun t => ‖u t‖^2) := by
  let S := (fun t => ‖u t‖^2) '' Icc 0 (h+s)
  have h0 := left_mem_Icc.mpr (add_nonneg hh hs)
  have hM : IsLUB S (sSup S) := isLUB_csSup ⟨_,mem_image_of_mem _ h0⟩ (growthUpper hg)
  have hpos : 0 ≤ sSup S := (sq_nonneg _).trans (hM.1 (mem_image_of_mem _ h0))
  refine ⟨sSup S,hM,hu.mono fun r hr => by rw [hr], fun t ht => ⟨sq_nonneg _,?_⟩⟩
  obtain ⟨hw,hd⟩ := hwork _ hM t ht
  have hτ : t ≤ h * (1+K^4) + s * (1+J^4) := by
    linarith only [ht.2, mul_nonneg hh (show 0 ≤ K^4 by positivity),
      mul_nonneg hs (show 0 ≤ J^4 by positivity)]
  have htm := mul_le_mul_of_nonneg_right hτ hpos
  have h0m := mul_nonneg ht.1 hpos
  linarith only [physical t ht, hramp t ht, hw, hd, graphUpper hz hu hM ht, htm, h0m]
#print axioms rawOfPhysical

theorem approxH (D : Domain d) (F : D.VDual) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ f ∈ D.H, ‖F - D.load f‖ < ξ := by
  obtain ⟨f,hf⟩ := D.load_approx F hξ
  refine ⟨D.projectV f,D.closure_V_subset_H (D.projectV_mem f),?_⟩
  have he : D.load (D.projectV f) = D.load f := by
    apply ContinuousLinearMap.ext
    intro v
    rw [D.load_apply, D.load_apply, real_inner_comm, D.projectV_pairing f (D.VEmbed_mem v),
      real_inner_comm]
  rwa [he]
#print axioms approxH
```
