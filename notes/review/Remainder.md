# Remainder evolution and Hardy's inequality

The review covered the abstract estimates in [Section 6](../../paper/main.tex#L1415-L1621). The application to the oscillatory approximation, including the final error, was still open at this stage. See the later [vector control review](VectorControl.md).

## Continuation

Write $i$ for the embedding of $V$ in bulk $L^2$. The path $w$ is continuous in $V$ on the closed interval, $iw$ is a primitive of $d$, and $d,g$ are square integrable in time. Almost everywhere,
$$
i^*g=w,\qquad d+g=f+Bw-N(w,g).
$$
The full $H^1$ form requires the identity embedding in $B$ in addition to the two negative transport terms. The forcing is minus the residual. The field $g$ may retain a pressure gradient. `Evolution.join` requires the same coefficients and matching endpoint states. The derivatives need only agree with the prescribed equations almost everywhere.

`continue_of_bound` uses a bound at the end of every solution prefix. A contraction gives local existence with lifespan depending on this bound, the full forcing norm and the operator bound for $B$. For each fixed $\delta$ finite concatenation suffices. `fast_existence` proves the prefix bounds first. `small_existence` separately treats zero initial data and pointwise small forcing with $e^{(1+(M+K)^2)T}\varepsilon<1$ for the relative bound $K$ on the unit ball. Small time-integrated forcing alone is insufficient for that statement.

## Uniform estimates

For fixed uniform $C\ge0$ and maximum length $T$, take
$$
G=8(2C^2+4C)^2+8C+7C^2,\quad E=e^{GT},\quad
R=2E(1+2(C+1)^2)+2C^2+1.
$$
Choose $K$ on $\|w\|\le R$ with $\|N(w,g)\|\le\|g\|/4+K\|w\|$. Only then require $\delta\le1$, $\delta C\le1/4$, $\delta K\le1$ and $(2C^2)^2 4E\delta^2<(1/8)^2$.

`FastBounds` uses a symmetric, operator-norm absolutely continuous primitive $P$ with $P'=R_0+\delta^{-2}A$ and uniform bounds $C$ on all three operators. The plus sign in $\langle Bw,iw\rangle+\delta^{-1}\langle Aiw,iw\rangle$ cancels the negative strain. Both $|\langle f,iz\rangle|\le C\delta\|z\|$ and $\delta\|f\|\le C$ are needed.

Project onto $\{(iv,\delta v)\}$ and take the first component. The self-adjoint smoothing gives a test with $\|iz\|\le2\delta C\|iw\|$ and $\|z\|\le2C\|iw\|$. The nonlinear term is bounded by $2C^2\|iw\|\|w\|^2$. Below the threshold $2C^2\|iw\|<1/8$ this is absorbable. The corrected energy dominates $\|iw\|^2/4$. Adding $\delta^2$ and integrating rules out first contact and gives $\|iw(t)\|^2\le4E\delta^2$ and $\int\|w\|^2\le2E\delta^2$.

`form_rate` gives $Y'=2\langle d,g\rangle$ for $Y=\|w\|^2$. Multiply by $t-(b-\delta^2)$ on $[\max(a,b-\delta^2),b]$. The left endpoint contribution vanishes and $Y(b)<R$ excludes $\|w\|=R$ since $R>1$. On a final interval of length $h=b-s$ with $f=0$ and $\|Bv\|\le M\|v\|$ the bound is $2E(h^{-1}+2(M+K)^2)\delta^2$. Uniform $O(\delta)$ error needs $h$ bounded below and $M$ bounded above.

## Hardy estimate

A positive defining function $F$ vanishes regularly at the wall. Write $m>0$ for a lower bound on $|\nabla F|^2+F^2$ and $L$ for a bound on the Laplacian. A convex enclosing ball gives $F\le K\,\mathrm{dist}(\cdot,\partial D)$ without convexity of $D$. Integrating the divergence of $|u|^2\nabla F/F$ for interior smooth tests gives $\|u/F\|_2\le\sqrt{10m+4L^2}\|u\|_{H^1}/m$. Graph closure, subsequence convergence and Fatou extend it to zero trace. `hardy_exists` factors $|iv|=\mathrm{dist}(\cdot,\partial D)r$ with $r\ge0$ and $\|r\|_2\le H\|v\|$. Fix geometry and $H$ before $\kappa$, then frequencies before $\delta$.

## Recorded checks

Existing objects were imported with `lean --stdin -j1`. The four entry types and 77 named declarations across 20 modules were checked. Only `propext`, `Classical.choice` and `Quot.sound` appeared. Counts exclude private helpers and generated projections.

| Remainder module | SHA-256 | Declarations |
|---|---|---:|
| Evolution | `0f47ece1d4c3b084c4aa45cdbb95b3a1cabfde4027cc8341044622da26627c69` | 6 |
| Local | `943754c26ed04a3eab28389edb74f75671c9d79596e9370f49e27295e332eda8` | 5 |
| Form | `b4b28c5a91e2bd6b8d6e3ee49de54191d1ec24dfcc16b027884a1072db54f17e` | 4 |
| Absolute | `182f70a95aeb06a7ebdf8f51c414e398001a1fa553056c739f79f324b7cd97df` | 2 |
| Correction | `04811afb188a35e5fcd27d406ce69922b3b7c285a4fc4b5a46579815bb849968` | 6 |
| Fast | `6f679e867898a2147b49d8b631299fe4b3139a7cecc0e4dfba24b9fd17f329c3` | 5 |
| MassRate | `26d61986c2614e9a2c6211726871ec7af1bfe7f076919ce4d7f7ee8155864f21` | 4 |
| Mass | `5d43424c962bb6560fbaad29b1413993ed5ab171a41f613ca6626901bc09c22e` | 5 |
| Average | `4b1cbce936171fedc8ce501bc0ae4f8e056bf6a351e32f72526ff03e3b7fcce2` | 2 |
| Rate | `f4a8234fbd629f146646e17e0034c356f85eccef86b7bc546ff659aded3565e3` | 4 |
| Control | `7585b6751e43b169df170ad1b4ac1f50980cff06b1873d03985287d3002be7a7` | 2 |
| Threshold | `b80ccf1b4454ab2f1640f0cef9b36814077c544c0606576b67808d8ae7be5a34` | 6 |
| Continuation | `ddc1ef74565a2af8bad1be38b0526d75db529c6b1a5a1c6a2d4eda024377365b` | 1 |
| FastExistence | `6825867abb04143480172337c53bdf53e7e23b96af4c17ff56a3bf22ab3654d6` | 1 |
| Small | `7953d95bb29adeb1a08027456f777218af58903b58b544dd6c215944adc477fb` | 1 |
| HardyGeometry | `5176f519e085cdc9f9e7f2690ebca0edcbd380540697cf4820e4fb3b6abc6578` | 5 |
| HardyDivergence | `7e4ac888dba7e84ad799d7de7dc96cd6902e85bcb3fa6ebd3ae04a61a3ecedd7` | 8 |
| HardyCore | `42ece8ba82420fbcd8193bf60a99e1967031e6a06ac2f4300cb8e244a390b986` | 2 |
| HardyLimit | `d8a3e78b809e0163b75cc77098aaaf002a5afaf8787118ef5a934ee62917d775` | 3 |
| Hardy | `f8a2b8dfd7ff7a795120abfd143506a0e4e4479468dafe9c3401b1f029daccb2` | 5 |
