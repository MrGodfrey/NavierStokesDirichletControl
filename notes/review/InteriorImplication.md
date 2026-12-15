# An alternative deduction of Theorem 1.4 from Theorem 1.3

For [the paper](../../paper/main.tex), lines 224–266, the seven modules below establish the following implication. The [delivered proof](InteriorDependencies.md) of Theorem 1.4 takes a direct route. A single-threaded check inspected 36 public declarations in these modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The check covered the use of solenoidal density in $V$ at its interface.

```lean
example : Targets.InteriorTracking → Targets.InteriorDensity :=
  Targets.InteriorTracking.density
```

| Module | Git blob |
|---|---|
| Energy/ReturnCoercive | `556d969d0e807f198341e95404ba05803bdb312d` |
| Energy/WeakPrimitive | `e8b5ea8c3b61486b4e68c404b52ba860512f39a2` |
| Energy/InitialReturn | `f5baa2dd6aa5309d8552c756be8e6e270980faab` |
| Energy/FixedTest | `7c5d72d2dc861cfa4182efc07bddbc2b21fa44d1` |
| Pressure/Separated | `ce462ec79a127ec698c96a7371f35f9568878d8d` |
| Pressure/SeparatedGraph | `ac6ab2b53f1087b4b0c67672c9bacebfa1f5905d` |
| Equations/InteriorImplication | `31040eb07f795c4a656b44eef2f38400df91a398` |

## Static tests and time primitives

Write $b(u,v,w)=\sum_j\int u_j\partial_jv\cdot w$. A separated solenoidal test $X(t,x)=\chi(t)Y(x)$ eliminates pressure. Integration by parts and skew symmetry give
$$
\int_a^b[-\chi'(u,w)+\chi R_w(v)]\,dt=0,\qquad
R_w(v)=(\nabla w,\nabla v)+b(v,v,w).
$$
Here $v$ is the $L^2_tV$ graph representative obtained by projecting the velocity and weak gradient together. The projection preserves both almost everywhere. For $g=(u,w)$ and $R(t)=\int_a^t R_w(v)$ this gives $\int\chi'(g+R)=0$. Mean-zero tests have compactly supported primitives. Correcting the mean with a smooth bump shows $g+R$ is constant almost everywhere, hence everywhere by continuity. Endpoint values come from the original path. The $L^1_tV'$ load extends the integrated formula continuously to every $w\in V$.

## Recovery near the initial time

Test with the initial datum $y\in V$. The identity and the unforced energy inequality imply
$$
(u(s),y)+\int_0^s R_y(v)=\|y\|_2^2,\qquad
\int_0^s(\|\nabla v\|_2^2-R_y(v))\le-\tfrac12\|u(s)-y\|_2^2.
$$
For $z=v-y$ and $F_y(z)=-(\nabla y,\nabla z)-b(y,y,z)$, the integrand equals
$$
\|z\|_V^2-\|z\|_2^2-F_y(z)-b(z,z,y).
$$
If $r=\|z\|_V\ge\varepsilon>0$, put $w=z/r$. Small $\|z\|_2$ ensures $\|w\|_2<1/2$, $|F_y(w)|\le\varepsilon/4$ by dual load approximation, and $|b(w,w,y)|\le1/4$ by interpolation with exponent $1-d/4>0$. The integrand is then at least $\varepsilon^2/4$. Its nonpositive integral yields arbitrarily early times with full $H^1$ error below $\varepsilon$. This is a selection of times, without any assertion of $H^1$ continuity at zero.

## Concatenation

Applying 1.3 with a zero reference and the whole domain as the control region supplies a local unforced path because the support stays away from zero. After choosing $0<t<T$ by recovery, apply 1.3 twice with the prescribed direction and patch. Reach zero by $T-t$ and follow the selected free path on the remaining interval. Concatenation preserves support and energy. Use density only for targets outside $V$, retaining both strict errors on one trajectory when the target lies in $V$.
