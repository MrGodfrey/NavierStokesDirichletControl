# Algebra of compact stresses, trace changes and energy estimates

The review of `5849c0c81d998aba45fa1e00849cfcd5f000a22a` established the identities and conditional estimates below. This early check covered nine modules, before verification of the underlying PDE constructions. [CompactStress](CompactStress.md) and [BoundaryImplication](BoundaryImplication.md) document later applications.

Lean 4.36.0 recompiled the nine files separately from the recorded source, reusing dependencies. The axiom check covered 43 public theorems, 26 definitions or abbreviations and two private lemmas in `Control/Switch`. All 71 declarations used at most `propext`, `Classical.choice` and `Quot.sound`. The stress modules were `Symmetric`, `Frame`, `Planar`, `Waves`, `Potential`, `Remainder` and `Assembly`. The remaining module was `Energy/BootstrapAlgebra`.

## Symmetry and pressure

For [the paper](../../paper/main.tex), lines 3211–3289, put $a=-2g_1$ and $b=-2g_2$. The two means vanish and $\int x_1 b=\int x_2 a$. Let $P_i$ replace the dependence on coordinate $i$ by a unit-mass bump times the coordinate integral, and let $\partial_i T_i=1-P_i$. The divergence of $(T_1,T_2P_1,T_3P_2P_1)$ telescopes to $1-P_3P_2P_1$. A product bump implements the last projection. The auxiliary component
$$
-\partial_1\operatorname{bump}\left(\int x_3a\right)
-\partial_2\operatorname{bump}\left(\int x_3b\right)
$$
supplies the other two rotational conditions by integration by parts. If $\partial_k H_{ijk}=R_{ji}-R_{ij}$, $T_{ijk}-T_{jik}=H_{ijk}$ and $T_{ijk}=-T_{ikj}$, then $R_{ij}+\partial_kT_{ijk}$ is symmetric with unchanged row divergence. In two dimensions it suffices to prescribe the first row $(T_1a,T_2P_1a)$ and reflect the off-diagonal entry.

The leading vector is $(\xi_d\xi',-|\xi'|^2)$. The first-order terms of the cosine and sine waves have opposite phase shifts. Their tensor squares cancel odd orders and retain the positive $L\otimes L$ term. In `wave_balance` this gives
$$
g+\sum_j\mathcal F_0(P_j)+\nabla\left(\tfrac14\sum_j|P_j|^2-\tfrac\kappa2\rho\right)
=e_d\left(g_d+\tfrac12\operatorname{div}M_{d\cdot}\right)
+\tfrac12\operatorname{div}(N^{-2}B+N^{-4}C).
$$
The pressure shift is $-18\rho$ in three dimensions and $-9\rho$ in two. The derivative acts on the entire variable shift. For fixed input, choose the support, stress, amplitudes and directions before varying $N$.

## Scaling the polynomial amplitudes

For lines 3514–3589 fix $q=r/\delta>0$ on each step. Applying the polynomial formula directly to $M=0$ would leave unit amplitude where $\chi=1$. Instead construct $\widehat M$ from $g/q$, with linear coordinates $\widehat m_k$, and take $\chi=1$ on its support. Set
$$
M=q\widehat M,\quad
\alpha_{kl}=\sqrt q(\widehat m_k/2+\mathbf1_{k=l}\chi),\quad
\rho=q\left(\chi^2+\sum_k\widehat m_k^2/4\right).
$$
Then $\sum_k\alpha_{kl}^2=\rho+q\chi\widehat m_l$, giving $M+\kappa\rho\,\mathrm{Id}$. Uniform normalized derivative bounds transfer with a factor $\sqrt q$. Bounds through order $k+3$ suffice for the $C^k$ divergence error. At $N=\delta^{-1}$ this gives wave bounds $B_*\delta^{-j}$ and error $O(B_*^2\delta^2)$ once the normalized bounds are proved. Assign distinct time frequencies to all 162 real waves in three dimensions or 18 in two.

An unverified variant for exterior real modes uses a positive relation $\sum_l c_l v_l=0$. The coefficients $b_{kl}=\sqrt{c_l}(a_k/(2c_k)+\chi\mathbf1_{k=l})$ give $\sum_{kl}b_{kl}^2v_l=\chi\sum_l a_l v_l$. For frequency dependence proportional to $n^{-1/2}$, pair $i^2,(P+i)^2$ with weights $s=i^2/P^2,1-s$ for $P$ larger than the number of pairs. Then $s/i+(1-s)/(P+i)=1/P$. Applying this to the exterior moment operators would require separate support and operator estimates.

## Parameter order and energy

In `switch_parameters` (lines 2064–2087), choose $\xi$ before $F$, then $s,\rho$ before $K$, and finally $h$. Thus the allowable projection error is independent of the incoming norm. Taking $C(1+K^4)h<1/2$ bounds the exponential by two.

For lines 1551–1604, 3442–3458 and 4547–4573 take $\rho=\delta^2,\varepsilon^2,\delta$, respectively. With decreasing weight $e^{2C(T-t)}$ the integrated estimate is $e(t)+\frac12\int_0^t Y\le B\rho$ up to first contact with one. Coercivity and $B\rho<1$ exclude contact. Before $Y=\|\nabla w\|_2^2$ reaches $K$, the bound $\rho(Y^2)'\le6AKY$ would force $K^2\le12AKB$ at contact. Choose $K$ first. The terminal estimate is
$$
\ell Y(s+\ell)\le(1+\ell D(1+K^2))\int_s^{s+\ell}Y.
$$
It requires uniform $D$ and positive $\ell$ independent of the small scale. The algebra alone does not establish time integration, continuation or convergence of Galerkin solutions.
