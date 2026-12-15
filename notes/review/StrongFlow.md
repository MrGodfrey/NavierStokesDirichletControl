# Abstract strong solutions and weak–strong uniqueness

The review checked the linear construction in `Stokes` and the restart argument in `Energy/Uniqueness*`. The single-threaded import check covered 54 public declarations in 14 modules. Only `propext`, `Classical.choice` and `Quot.sound` appeared.

## Linear form

`Stokes.solve` takes complete real Hilbert spaces, a continuous compact injection $i$, $x\in V$ and $f\in L^2(H)$. Projecting onto the closure of the range before spectral truncation preserves the projected forcing pairings against $iz$. Compatible mass and form projections give the finite equation for every $z\in V$. Difference estimates give Cauchy convergence in $C([a,b],V)$ and for derivatives in $L^2(H)$. One common almost-everywhere subsequence handles every test.

`StrongSolution` records the initial state, continuity, the primitive of $d$ and the form equation. The derivative belongs to the closed range of the projection almost everywhere. Moving that projection to $d$ yields, for each $t$,
$$
\|w(t)\|_V^2+\int_a^t(\|d\|_H^2+\|d-f\|_H^2)
=\|x\|_V^2+\int_a^t\|f\|_H^2 .
$$
For $x=0$ and $f$ orthogonal to the range, $w=d=0$ works even when $d-f\ne0$. Uniqueness is pointwise for $w$ and almost everywhere for $d$. The full form `D.VGraph_inner` requires adding $iw$ to the physical right side to cancel the mass term. Spatial $H^2$ estimates and pressure regularity require elliptic analysis.

## Restart

For [lines 2158–2177](../../paper/main.tex#L2158-L2177), compare a free Leray–Hopf path $u$ with a continuous form-space solution $w$ from the same datum, with square-integrable time derivative in the velocity space and the physical equation on all form tests. Fixed tests and moving difference quotients give absolute continuity of $\|w\|^2-2\langle u,w\rangle$. Only the energy inequality is needed for $u$.

After cancellation of gradient terms, `rate_expansion` leaves $b(u-w,u-w,w)$. The uniform form bound and $L^4$ interpolation absorb the gradient error. Grönwall gives equality on the closed interval. `Free.restart_unique_strong` first selects an admissible energy restart in any open subinterval. It then compares every strong solution over its common lifetime. Existence over a positive interval is a separate input to the [regular window argument](RegularWindow.md).

| Module | Git blob at review |
|---|---|
| Stokes.Stage | `d28c31d7168ce4496995b19f8f12a7cc4a625913` |
| Stokes.Balance | `0ee9fbc88d3031ecf03d0bb0501343366b3c6f27` |
| Stokes.Projection | `10cfc4a122e42f0b8fcb4a35af86b1c2ad591c34` |
| Stokes.Cauchy | `acb2bfd55e2c5e6f28ebe65b1cf1a5430858be43` |
| Stokes.Primitive | `53fb41a1089f74a86849ba001c4895155fd4fb04` |
| Stokes.Limit | `8188c020d4425c600ad0d37763bd57b372de0729` |
| Stokes.Calculus | `bf99a3a5522ff5e5eaf48e2fff3390da81e13f20` |
| Stokes.Identity | `3b71e17ad9bfbe0c887bc908d2580e42dc1ac35f` |
| Stokes.Maximal | `5ba69cced62147ff2d281bdd39413f5342fae4ad` |
| Energy.Uniqueness | `f671b4f9d7ccbcf183fb76367e1ba1d6a6b7b4b9` |
| Energy.UniquenessDerivative | `dc175e27ea7f5e30bc78290b0ec7052252f00733` |
| Energy.UniquenessEnergy | `729a722e5b8af5710105cc559589f08f55d9079f` |
| Energy.UniquenessGronwall | `a615ef93c7ff06ab420327b3d94869d230924ada` |
| Energy.UniquenessPair | `6ee54188a92211dab4e7369e3483066485097d5c` |
