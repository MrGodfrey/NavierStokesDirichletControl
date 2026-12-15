# Initial mathematical review

The starting point was `92332733f8aae08893da8e6c3bffcae166a2ee89`, with the first plan at `d7d35cc`. Line numbers refer to the [paper](../../paper/main.tex). At this stage all four theorems were open. Only the conditional chain lemma and finite arithmetic checks below had been tested. The analytical proposals, including their Carleman and Stokes prerequisites, required later verification. See [Delivery](Delivery.md) for the final audit.

## Required conclusions

Use $d=2,3$, arbitrary $T>0$, a smooth bounded connected open domain, the weak zero normal condition in $H$ and $V=H^1_0\cap H$. Neither simple connectivity nor control on every boundary component is required. A free trajectory includes its specified continuation in three dimensions.

- **1.1, lines 158–168.** For every relatively open nonempty patch $\Gamma$, datum in $\overline{V_\Gamma}^{L^2}$ and $0<\tau<T$, attain the initial state strongly and agree with the prescribed free solution at every time of $[\tau,T]$. Require weak continuity, distributional pressure, no body force, $L^2_tV_{\Gamma,n}$ regularity, normal trace $gn$, vanishing off the patch and zero total flux. For data in $H$ allow any relatively open nonempty subpatch and $g$ smooth and compactly supported there before $\tau$.
- **1.2, lines 206–219.** For both data in the closure, require strong continuity at the specified terminal time and strict $L^2$ error below $\eta>0$. For $y\in V_{\Gamma,n}$ the same terminal error must belong to $V$ and have $H^1$ norm below $\eta$, preserving the exact trace.
- **1.3, lines 246–253.** For any prescribed unit direction $e$, any nonempty open $\omega$, any $H$ datum and any free trajectory, require a Leray–Hopf solution with force $e\zeta$ for real $\zeta\in C_c^\infty((0,\tau)\times\omega)$ and agreement throughout the closed tail.
- **1.4, lines 257–266.** Use the same directions and regions with support in $(0,T)\times\omega$. Require strict $L^2$ approximation for all $H$ data and targets, together with strict $H^1$ approximation for targets in $V$.

For arbitrary patches the closure definition avoids the extra assumptions in lines 127–130. The tracking argument at lines 3833–3843 needs an endpoint difference in $V$. Strong $H^1$ continuity on a final interval propagates zero trace to the endpoint. Weak $L^2$ continuity and isolated $H^1$ membership alone do not suffice.

## Conditional selection

[Iteration/Chain](../../NavierStokes/Iteration/Chain.lean) had SHA-256 `501a7e60a0ee4048789d7976ff42b78356ea6122f1efb0e41be3f4caa9126bfc`. Lean 4.36.0 reported only `Classical.choice`. From $P_0(a)$ and existence of a witness $w$ and successor $y$ satisfying $R_j(x,w,y)\land P_{j+1}(y)$ whenever $P_j(x)$, the lemma selects entire sequences of states and witnesses. Witnesses may include whole controlled arcs. Lines 2879–2952 still require one-step existence, a schedule, common compact support, smooth convergence, the weak equation and energy inequalities across accumulation and an admissible restart of the given solution.

## Candidate remainder estimates

At lines 1557–1584, $Y=\|\nabla w\|_2^2$ starts at zero. If $\int Y\le C_2\delta^2$ and $Y\le K$ on a solution prefix, then $Y(t)\le C_1(C_2+K^2C_2\delta^2+\varepsilon\delta)$. Choose $K>C_1(C_2+1)$ before shrinking $\delta$ to exclude first contact.

For the variants at lines 3447 and 4561 suppose $\int_0^tY\le C_2\lambda$ and $Y'\le C_1((Y+1)/\lambda+Y^3)$ with $\lambda=\delta^2,\varepsilon^2,\delta$ respectively in the three applications. Multiplication by $2Y$ at first contact gives
$$
K^2\le2C_1C_2(K+1+K^3\lambda).
$$
Take $K>\max(1,6C_1C_2)$ and $\lambda\le K^{-2}$ for a contradiction. Uniformity requires uniform input constants. Final smoothing still needs a fixed interval.

For lines 1489–1535, 3433–3441, 3654–3672 and 4518–4534, minimizing $\|v-f\|_2^2+\delta^2\|\nabla v\|_2^2$ gives a self-adjoint contraction $S_\delta$. Comparing with zero and $w$ in the minimization space gives $\delta\|\nabla S_\delta f\|_2\le\|f\|_2$ and $\|w-S_\delta w\|_2\le\delta\|\nabla w\|_2$. The corrected energy uses $2\delta S_\delta(M_sS_\delta w)$ without idempotence. The response argument requires minimization on the full form space.

## Torque and compact stress

At lines 3016–3051, 3135–3182 and 3544–3566, use $\mu=(1+i)\sqrt{n/2}$ and $B\cdot n=-\Delta_S\phi/\mu$. Symmetry cancels the contraction against $DK$, and tangency removes the pressure and remaining flux. Thus
$$
m(\mathcal F_1(A))=-\tfrac12\operatorname{Re}\left(\mu^{-1}\int_S\Delta_S\phi\,\overline{K\phi}\right).
$$
Rotation makes $K$ skew-adjoint and commuting with $\Delta_S$. For $\phi=a+iKa$ with $a$ real the integral equals $-2i\|\nabla^S Ka\|_2^2$. The torque is $\|\nabla^S Ka\|_2^2/\sqrt{2n}$ and conjugation reverses it. Local approximation must give $Ka\ne0$. Periodicity excludes a nonzero constant derivative. Normalize distinct positive frequencies to opposite unit torques. Amplitudes $\sqrt{r/\delta}(\chi\mp m/(4r))$ then contribute $-\chi m=-m$. The first correction is essential.

At lines 3211–3291 set $u=(\xi_d\xi',-|\xi'|^2)$. With independent signs $s,t=\pm1$ the coefficients below give $\sum m_u u\otimes u=M$ for symmetric $M$.

| Dimension | $\xi$ | $u$ | $m_u$ |
| --- | --- | --- | --- |
| 3 | $(s,0,4)$ | $(4s,0,-1)$ | $M_{11}/32-sM_{13}/8$ |
| 3 | $(0,s,4)$ | $(0,4s,-1)$ | $M_{22}/32-sM_{23}/8$ |
| 3 | $(s,t,1)$ | $(s,t,-2)$ | $stM_{12}/4$ |
| 3 | $(2,0,0)$ | $(0,0,-4)$ | $(M_{33}-(M_{11}+M_{22})/16)/16$ |
| 2 | $(1,3s)$ | $(3s,-1)$ | $M_{11}/18-sM_{12}/6$ |
| 2 | $(2,0)$ | $(0,-4)$ | $(M_{22}-M_{11}/9)/16$ |

Rational arithmetic verified all six and three symmetric basis matrices. The unweighted sums are $c_d I$ with $c_3=36,c_2=18$. Choose $\chi=1$ on the support of $M$, $C\ge1+2\max_u\|m_u\|_\infty$ and $\alpha=\chi\sqrt{C+m_u}$. The weighted sum is $M+c_d C\chi^2 I$. For $\psi=N^{-2}\alpha e^{iN\xi\cdot x}$ the field $P=(-\nabla'\partial_d\psi,\Delta'\psi)$ after removal of phase is $\alpha u+iN^{-1}v+N^{-2}w$, where
$$
v=(-\xi_d\nabla'\alpha-\xi'\partial_d\alpha,2\xi'\cdot\nabla'\alpha),\qquad
w=(-\nabla'\partial_d\alpha,\Delta'\alpha).
$$
Adding real and imaginary squares leaves error $N^{-2}(v\otimes v+\alpha(u\otimes w+w\otimes u))+N^{-4}w\otimes w$. The phase cancels before differentiation. For row divergence and $f'=-2g'$, take $E_N=\operatorname{div}\mathcal R_N/2$, $p_c=\sum_j|P_j|^2/4-c_d C\chi^2/2$ and $F=g_d+f_d/2$. Give each real and imaginary part a distinct positive time frequency.

A possible planar variant rotates to $e_2$. A bounded domain admits no nonzero translational symmetry. With a unit-mass bump $\zeta$ and $f_1=-2g_1$, taking $f_2=-(\int x_2 f_1)\partial_1\zeta$ gives zero mass and $\int x_1f_2=\int x_2f_1$. The planar response and terminal estimates remained separate obligations.

## Prescribing terminal time

For lines 1757–1774(ii), first choose a terminal strong motion from rest of length below $T/3$ reaching within $\eta/2$. Extend backward by rest. For $Y=\|\nabla w\|_2^2\le1$, the difference estimate $Y'\le C(2+\|U_f\|_{H^2}^2)Y$ gives a uniform factor $\exp(C(2T+\|U_f\|_{L^2_tH^2_x}^2))$. Choose a perturbation radius before choosing the incoming arc. Start at a free regular time $t_0<\min(\tau,T/6)$, approach zero within that radius in less than $T/6$, then use the fixed terminal control after free waiting. Compact support, matching velocities and energy balance permit concatenation. This gives approximation and leaves exact null control, controlled references and the quantitative linear observation estimate as separate questions.

## Original selection check

```bash
{
  cat NavierStokes/Iteration/Chain.lean
  printf '\nset_option pp.universes true\n#check @NavierStokes.Iteration.chain\n#print axioms NavierStokes.Iteration.chain\n'
} | lean --stdin
```
