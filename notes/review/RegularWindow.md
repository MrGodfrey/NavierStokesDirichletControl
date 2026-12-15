# A regular interval of the prescribed free solution

[Strong.regular_window](../../NavierStokes/Strong/RegularWindow.lean#L41-L67) selects $s<p<q<t$ for every $a\le s<t\le b$ inside a free Leray–Hopf trajectory on $[a,b]$ in dimension two or three. The selected solution remains the prescribed one up to $b$. Smoothness is asserted locally around $[p,q]$.

## Restart and regularity

`Free.restart` chooses $r\in(s,t)$ from the full-measure set where $u(r)\in V$, strong right continuity and the energy inequality from $r$ hold. The local strong existence time $T$ depends on the initial graph norm. `regular_interval` chooses $r<y<\min(t,r+T)$, and weak–strong uniqueness in `eq_free` gives equality throughout $[r,y]$. A second admissible restart $p\in(r,y)$ and $q\in(p,y)$ keep both endpoints inside one open regular interval.

`Regular.load` sets $f=G-\iota w$. Then $-u'-f=(u\cdot\nabla)u$ and $-\Delta u+\nabla P=f$, with the correct signs. Starting with a smooth $L^2$-valued load, `SmoothLoad.bootstrap` lifts a smooth $H^k$ load to $H^{k+2}$ velocity. The time derivative and the continuous bilinear map `highConvection` from $H^{k+2}\times H^{k+2}$ into $H^{k+1}$ give the next order for the same load. All orders use one open interval. The product identities use representatives of weak derivatives.

`Tower.derivative` differentiates identities against fixed spatial tests. For a spatial derivative word $l$, `Tower.model_error` uses derivatives through $|l|+d$ and pointwise bounds up to the spatial boundary. `joint_deriv` and `joint_smooth` apply relative differentiation on the spatial closure. `field_ae` identifies the representative at each time. `Stokes/NormalEquation` supplies pressure and the classical equation. The Stokes constraint and membership in $V$ give zero divergence and wall data.

## Recorded checks

The five files below compiled individually with `lean -j1 -DautoImplicit=false` and existing dependency objects. The audit covered 693 named declarations in 108 modules. Two finite index definitions were axiom-free. The remaining 691 and the window theorem used only `propext`, `Classical.choice` and `Quot.sound`. For `Stokes/Normal*` only interfaces and kernel dependencies were checked.

| Module | SHA-256 at review |
|---|---|
| Strong/Bootstrap | `c09a23012fe09d276efb7dff7480752c4d9b315a8837660c1df95c7ec28ab7da` |
| Strong/Tower | `21b1f410dde8e0ba897ce6e0b67859cacc8a3bbdcbf5b80f0c270863996c7fcb` |
| Strong/Joint | `75ed34077b47e895d9313fb3770722806a4692f221ecc63149e3966492674932` |
| Strong/Field | `2d6715bcfe1b9299a59e8bbc3a3f2db958deae80eebf25f82104c47a0ab952cb` |
| Strong/RegularWindow | `95b2265dc91216b3280fa98ac2d221b7e6eb55e1e41c28fa880415a1a1462e7f` |
