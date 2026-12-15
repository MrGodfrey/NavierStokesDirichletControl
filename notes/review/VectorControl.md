# Vector interior approximation in Sections 3–7

The review compared [lines 525–547](../../paper/main.tex#L525-L547), 856–893 and 1751–1789 with `Control.VectorSteering` and `Control.VectorTail`. For $d=2,3$, any admissible domain, any nonempty interior open set $Q$, $x,y\in V$, positive duration and positive tolerance, the construction produces a smooth vector force compactly supported in the open time interval times $Q$ and reaches the target within the prescribed full $H^1$ error.

## From prepared data to arbitrary form data

`D.layerDrives` provides `ShortDrive` for a nonlinearity satisfying `Relative`, `Realizes` and `Advects`. `Strong.StokesH2.physical_exists` supplies one physical operator satisfying all three. A prepared state is the endpoint of a free strong solution of positive length. `ShortDrive.prescribed` fixes its terminal time. For arbitrary $x\in V$ and $a<\tau<b$, `ShortDrive.vector_arc` chooses $s\in(a,\tau)$ strictly inside the initial local free lifetime. The path on $[a,s]$ prepares the state. The controlled segment ends at $b$ and a free extension beyond $b$ permits regularity up to that endpoint. The same force vanishes on the two free pieces.

## Parameter choices and signs

- `slowFlow` approximates $x-y$ in the form graph by a smooth compactly supported solenoidal field. The final velocity subtracts this approximation from $x$ and adds a small correction. Choose $\varepsilon$ within the time budget with $C\varepsilon<1$ and below the squared tolerance. The amplitude threshold may then be prescribed. `exact_flow` corrects the negative residual with zero trace.
- `innerConstruction` supplies the layers, mean flow and pressure corrections. `close_layer` uses the momentum residual and exact divergence and wall cancellation. `InnerConstruction.buildsLayers` replaces $K$ by $K/48$ and `OuterResponse.rapid_family` uses $24\kappa+L.C\delta<K$. Fix $s<\varepsilon$ and $M$ before shrinking $\delta$ so the final interval does not collapse.
- With Hardy constant $H$, `rapid_correction` takes $K=1/(8H^2)$. The bulk and wall-weighted errors are separate. For approximate force $F+L$ the correction uses $-L$ and the two negative transport terms. `rapid_drive` recovers $F$ exactly. On the tail $L=0$ and $(\varepsilon-s)\|w(\varepsilon)\|^2\le C\delta^2$. This supplies the physical hypotheses left open in [Remainder](Remainder.md).
- [FixedDrive](../../NavierStokes/Control/FixedDrive.lean) fixes a final segment from rest, determines the allowable perturbation, then obtains a uniform radius for free waiting near zero. Only then is the incoming state steered close to zero. Positive waiting time fills the prescribed duration. This avoids the general local null-control lemma in the approximation step. `VectorArc.leray` supplies the pressure formulation and energy balance. `classical_from` gives pointwise regularity after preparation.

## Recorded checks

`test_vector` verified the physical operator, strong and Leray–Hopf formulations with common velocity and force, strict terminal accuracy and smooth representatives from the prepared time. `test_short_vector` chose $t=L/2$ with $0<\tau<t$ for any $L>0$. Neither requires prepared input. `D.vector_steering` uses `range_VEmbed`, `smallH1_iff_VNorm` and `VNorm_embed`.

The single-threaded import check of both examples and 13 declarations covering these constructions returned only `propext`, `Classical.choice` and `Quot.sound`. Existing objects were used. General $H$ data, exact null control and the scalar and boundary reductions were outside these tests.
