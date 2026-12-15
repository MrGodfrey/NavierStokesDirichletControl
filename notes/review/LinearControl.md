# Linear interior control by duality

The 12 modules below prove null control with the stated cost and spatial localization under weighted observability and continuous drifts adjoint under time reversal. The review compared [the paper](../../paper/main.tex), lines 1638–1640 and 2546–2640, with the strong-solution, mass embedding and weight estimates. The build `lake --no-cache build NavierStokes.Linear.Interior` succeeded with one thread. The 77 public names checked used only `propext`, `Classical.choice` and `Quot.sound`. See [InteriorDependencies](InteriorDependencies.md) for how the later tracking proof supplies the inputs and smooths the control.

## The adjoint identity

For a continuous compact injective embedding $i:V\to H$, the drift appears on the right. At almost every time, for every $z\in V$,
$$
(z,w)_V+(iz,d)_H=(iz,f+B(t)w)_H,\qquad
iw(t)=ix+\int_a^t d(r)\,dr .
$$
The initial value lies in $V$, the path is continuous in $V$ and the mass derivative is Bochner square-integrable. The Volterra argument uses weight $e^{2M^2(t-a)}$ and squared contraction factor $1/4$. Arbitrary finite interval lengths and bounded continuous drifts are allowed. Density of the range of $i$ in $H$ is unnecessary.

Reflection $r(t)=a+b-t$ preserves restricted Lebesgue measure and gives derivative $-e(r(t))$ for the reflected path with original derivative $e$. The adjoint condition $(iz,B(t)v)_H=(iv,C(r(t))z)_H$ cancels the drift terms. The symmetric form terms also cancel. For the reflected homogeneous solution with datum $y$,
$$
(iw(b),iy)_H=(ix,iu(b))_H+\int_a^b(f(t),iu(r(t)))_H\,dt.
$$

## Constructing the control

Let $Oq(t)=Piu(r(t))$ and $Zq=iu(b)$ on homogeneous trajectories. The bound $\|Zq\|\le K\|Oq\|$ makes $-(ix,Zq)$ a bounded functional of the observation. Hahn–Banach and Riesz give a representative $F$ of norm at most $K\|ix\|$. Set $f=P^*F$. Choosing $y=w(b)$ after solving the forward problem gives $\|iw(b)\|^2=0$ and hence $w(b)=0$. Terminal tests in $V$ suffice.

For the physical velocity space $P=\mathbf1_S$ is a self-adjoint contraction for every measurable $S$. The force is spatially zero almost everywhere off $S$ at each time, with no increase in the Bochner norm. This step gives a vector control. Smooth compact support and reduction to a single component require additional constructions.

## Cost and assumptions

The reflected mass satisfies $E'\le M^2 E-\|u\|_V^2$. For $0<\ell\le1$, integrate from the middle third with weight powers 16 for observation and 3 for the state, using $q=\kappa(\ell^4+\ell^8)/(t(\ell-t))^4$. Absorbing $3/\ell$ gives squared cost $\exp(C\ell^{-4})$, so the exponent for the norm is half as large. Setting $\ell=h/6$ preserves the order $\exp(C'h^{-4})$ when all parameters are uniform.

`WeightedObservation.control` assumes the Carleman estimate, compatible geometry, thresholds, reflection identities and drift bound. Its abstract formulation alone does not ensure uniformity in $\ell$. The graph inner product includes mass, so the forward right side contains $+iw-\operatorname{div}(B_0\otimes w+w\otimes B_0)$ and the reverse one contains $+iu+(Du+Du^T)B_0(r(t))$. These continuous drifts suit the smooth background of Section 11.1. Possible jumps in Section 7.1 need a divergence-form argument. Time translation, adjoining the free and zero pieces, pressure recovery, $H^2$ regularity and convolution fall outside this module check.

| Linear module | Source SHA-256 |
|---|---|
| Control | `0adbc6b23e9e72c443ab64150d55fba3cd5dcee761ac395d5f69c3dbd8fb6528` |
| Duality | `6279eb4ace339b2f56d1692c69ec1a05ce11895a4bd384410ca281040e9d2ec0` |
| Existence | `ed0ca20bcbd94f7afd8a2b9d35ca49e717ac96ae281bab9644ebdd6ee75de866` |
| Extension | `5eb9f0ebc6a835914689bfb3872e45b1e06d5f00a89eb2804391bb099091fb46` |
| Interior | `e3bbe23058936e17f8f95c1e959f3396985ad10612a677260fc70fe629f0b8cf` |
| Mass | `499be75579e763a8fdf75dd092ea2c16b230acb6e51e228c8878c47d4b7a349b` |
| Operator | `9d97bbb6123e419976403767d24d08d6f1c78e26afae57705aeff78df6db0f5b` |
| Reflection | `af5356a37cf85da1fdbcece045b7ab2ca82d337e7dea39f2a9212d07c0c8a5bb` |
| Restriction | `7969b9ddc8b454e28b4ae6b3b4442f63fd28f598dafadd22dc82670ae318438f` |
| Trajectories | `4e0328dea2fcba8987b436357a88021f1cb91afee21326d8225aad1b1c22fc90` |
| Volterra | `37e7fa02bd93e3a135282c40e94835eb5caede563eae4c315b0b14e4d0698e63` |
| Weight | `3a48e4931ee213cd42ccb70f7c36f7225d3f31432bcb4c9bdcd2bb1e7f31a355` |
