# Interior observability and null control

[Section 11.1, lines 2567–2644](../../paper/main.tex#L2567-L2644) is compared with [UniformSupport](../../NavierStokes/Observability/UniformSupport.lean). The result gives unweighted local observation for the strong adjoint in dimensions two and three with a fixed smooth background. The nonlinear reductions to one direction or to normal control are separate steps.

## Uniformity and data

Fix a smooth bounded domain $D$, a smooth space-time background $B$, a nonempty open $S\subseteq D$ and a window $[p,b]$. The constant $C\ge0$ in `Heat.terminal_observation` works for all $p\le a$, $a+\ell\le b$, $0<\ell\le1$ and all homogeneous adjoint solutions in the stated class.

$$
\|i w(\ell)\|^2\le e^{C/\ell^4}\int_0^\ell\int_S|i w(t,x)|^2\,dx\,dt .
$$

Here $i$ embeds the form space into the velocity space. In the reversed time variable, $w(0)$ belongs to `VGraph`, `Linear.Solution` gives continuity in this space on the closed interval, and $w(\ell)$ corresponds to the initial time of the backward problem. This suffices when the forward terminal state supplies the adjoint datum. The statement does not cover arbitrary $L^2$ terminal data directly. A positive-length window is needed for an application.

For `Heat.uniform_support` one $C\ge1$ works for all such intervals of length $h$ and all form data $x$. The vector control vanishes outside $(a+h/3,a+h/2)$ and, at each time, almost everywhere off $S$. Its space-time $L^2$ norm is at most $e^{C/h^4}\|ix\|$. The forward solution vanishes throughout $[a+h/2,a+h]$. The separate theorem `Linear.smooth_interior` produces smooth compactly supported controls with a small final error.

## Pressure and endpoints

1. `DriftBounds.columns_time` uses $B(a+\ell-t)$, with a minus sign in the time derivative. Compactness bounds spatial derivatives through order three and one spatial derivative of the time derivative. Constants may depend on the fixed background. `AmbientFlow` preserves the field on the closed spatial domain. `AmbientEnergy.bounded` controls the endpoint energy and `Jets.Represents` supplies the higher energy $K(t)$.
2. The reversed equation is $u_t+\nabla\pi-\Delta u=(Du+Du^\top)B$. Put $\tilde\pi=\pi-B\cdot u$. The new right side has components $\sum_j(B_j\partial_j u_i-u_j\partial_i B_j)$. Using the divergence constraints on $u,u_t$, `PressureDivergence.shifted_lap` gives
   $$
   \Delta\tilde\pi=\sum_{i,j}\big[\partial_i B_j(\partial_j u_i-\partial_i u_j)-u_j\partial_{ii}B_j\big].
   $$
   Both terms of the time derivative of $B\cdot u$ remain. Neither a boundary condition nor a divergence condition on $B$ is required.
3. Zero wall values of $u,u_t$ and the sign of the normal weight derivative give a nonnegative heat flux. `PressureFlux` adds a divergence-free rotational correction whose flux integrates to zero. No pressure trace is prescribed. `PressureRemainder.wallError_le` uses the $H^3$ trace estimate, retaining the positive surface normalization. `PressureLocal` subtracts a constant on a constructed $O\Subset S$ and applies Poincaré.
4. Test with $\chi\nabla\tilde\pi$, where $\chi=1$ on $O$ and has support in $S$. For $J=\int u\cdot\chi\nabla\tilde\pi$, the derivative includes both $u_t$ and $\tilde\pi_t$. `PressureFamily.uniform_criterion` bounds $|J|$ and the local pressure gradient energy plus $J'$ by $E$ with $E^2\le CVK$, where $V$ is the unweighted local velocity mass. Set $r=\kappa(\ell^4+\ell^8)/[t(\ell-t)]^4$ and $R=r(\delta)=r(\ell-\delta)$. The weight $r^2 e^{-2A(L,r,1)}(1-r/R)$ is nonnegative on $[\delta,\ell-\delta]$ and vanishes at both ends. `PressureIntervals` and `PressureTransfer` exhaust the open interval, retaining $e^{-2A(L,r,0)}/r^2$ on $K$.
5. `HeatDecay.endpoint_zero` handles both endpoint limits through $[t(\ell-t)]^4/s$. `AdjointInterval` keeps the right-minus-left boundary sign. `HeatEndpoint.open_estimate` uses nonnegativity, local integrability and uniform bounds. The time integrals of mass and observation are separately integrable.

## Absorption and cost

For fixed $L\ge8$, $\kappa\ge\kappa_0\ge272$, `slab_estimate` gives $m\le C(r_0+v)$ with mass weight $e^{-2A(L,r,0)}r^3$, weighted higher energy $r_0$ and unweighted observation $v$. `StrongEstimate.estimate` applies [the weighted adjoint estimate](WeightedAdjoint.md) with $\varepsilon=1/[2(C+1)]$ and $\kappa=\max(\kappa_0,\kappa_1)$ to get $m\le2Cv$. `AmbientEnergy.obs_eq` and `mask_norm` identify the restriction. The positive factor `bound(L,16)` cancels in `Estimate.observable`.

On the middle third, $t(\ell-t)\ge\ell^2/9$ gives $1\le r\le2\kappa 9^4/\ell^4$. The lower mass bound is $e^{-\mathrm{loss}/\ell^4}$ with $\mathrm{loss}=4\kappa 9^4 e^{10L}$. Energy propagation costs $e^{M^2}$. Absorbing $3/\ell$ gives the squared-norm exponent constant $\mathrm{loss}+3e^{M^2}C_1$. Taking a square root on a slab of length $h/6$ contributes $6^4/2=648$. The initial free third uses the forward energy estimate.

`Observable.control` cancels the initial pairing on the observation range. In `null_control` the forward terminal value supplies the adjoint datum, forcing its squared norm to vanish. `Supported.on_observable_slab` shifts time, extends by zero and uses uniqueness on subintervals.

## Recorded verification

The import graph of `StrongEstimate` excluded `TerminalEstimate`, `UniformSupport`, `Linear.ObservableSupport` and `Linear.Interior`. The estimates `slab_estimate` and `Background.weighted` had no upstream dependency on `Linear.Control`. The support argument used `interior_null_control`. The review found no circular premise.

A single-threaded build of `NavierStokes.Linear.SmoothingControl` succeeded. The recorded `#print axioms` checks covered 597 named public declarations in 80 modules and separately `Linear.smooth_interior`. Only `propext`, `Classical.choice` and `Quot.sound` appeared. The mathematical review concentrated on the argument above.

<details>
<summary>Reviewed module hashes and declaration counts</summary>

| Module | SHA-256 | Declarations |
|---|---|---:|
| Linear/Control | `0adbc6b23e9e72c443ab64150d55fba3cd5dcee761ac395d5f69c3dbd8fb6528` | 6 |
| Linear/Interior | `e3bbe23058936e17f8f95c1e959f3396985ad10612a677260fc70fe629f0b8cf` | 5 |
| Linear/Mass | `11171005793f3b7a7a0dcf427ffa6f64b7062b188ba5f5c01043d129b20d7352` | 4 |
| Linear/ObservableSupport | `b84d21bdc976a2d0ca9f23e7f7e73720aee6e168cccbf45facf419eba49d70e1` | 3 |
| Linear/SmoothingSupport | `18d427a492dd03f05484fc63cbce880de8466b310525ec9c1289eb7dea8fc70f` | 2 |
| Linear/Support | `ad5aef1d8d42a4afa1ed51bd7676864ca8c933844c11bc94d4343abba160d424` | 3 |
| Linear/SupportTime | `a22298d715664dfcb86fade6647ac0331032728490518cda2df52e1e00fa342f` | 5 |
| Linear/SupportWindow | `eae8fe551b36830dd7be86c196010f1628be3d73d50fc1065624ecce48c0b6eb` | 4 |
| Observability/AdjointAbsorb | `1676611ae41e9bd73fea61c77e4915059f42e133dc432e43d0e6b36b9d319c17` | 4 |
| Observability/AdjointCarleman | `3c90a5940e87d554da414b3f1562dd2b72c84fa9ea5b9aaeac27e8b44bb43157` | 2 |
| Observability/AdjointGain | `0fc0f8ba1b08965904002496270e4ba3729d13b56a3c4a7afd3d6948ca2f3cbc` | 9 |
| Observability/AdjointInterval | `895e5258cab2a83b6aec7c53aeee04b9f24e9815a03fd2909511ee8471edd114` | 10 |
| Observability/AdjointPressure | `6d901251589480bb6854b0f3efbc32fcfe267e427cec2762221a594809d29781` | 3 |
| Observability/AdjointSlab | `b5d8aaabf6dbb32bb9bc265ec78230a8e068ed844259828d1ab06f291b264142` | 13 |
| Observability/AdjointSlice | `8ae8820be7ad72a009e61bdb5842ea53d560287caeb1649e5c1263203848ea11` | 14 |
| Observability/AdjointSource | `dc400e4f7f35d8cf6c1f051d0185b7c89541382e0328637a8737c8504d659135` | 10 |
| Observability/AdjointSpatial | `00d787c7ad766b42ab7ef3635c5cb8c8ebafc136baa8e36b9e1386a2ca721e63` | 10 |
| Observability/AdjointTransfer | `1f8253bc8ef908dfccd2cb2cd5ce9df46731ff73cdd39caf1108001c1f7551f7` | 5 |
| Observability/AmbientEnergy | `d12f7c1957d516dcc7654bdd34d184ff6b913fbfadebd4be04300b3b5dfc9533` | 6 |
| Observability/AmbientFlow | `ef9f2bb493ab2a67a0bb61e047ccb84689c9e7da5b20be2cd0d4f539ca163db6` | 10 |
| Observability/AmbientJet | `d497fb8c3f963c9e20bc97d8f41a66ab41df56719cff1ca6b9bd3f9358747f04` | 2 |
| Observability/BoundaryForm | `94ad0631b39280c82fae3fd19e769606cf6078a4ec3a9854af328f94d68297fd` | 3 |
| Observability/ClassicalJet | `56a3b915ff37d936ab0a53e98e4ec755a83dacbf1b158c3ff9723ac562c0ac58` | 12 |
| Observability/Critical | `89439084670110252658bb9783e09b28154c195d08d0a8610dcec6d19c74b274` | 2 |
| Observability/Defining | `e8b766bbe54ae03d8aac84f5aef6bc47404e5f7dffa77912922b24b34bd0cb6b` | 3 |
| Observability/Displacement | `dd8028e40c98054efdb9eaaa2b33f6ba37baaa62ecfdd6abac26906165656a9f` | 6 |
| Observability/DriftBounds | `cd5c7d34e82621fda68115d5bee210b35f98a1d7360976f10da21de097afabed` | 5 |
| Observability/Frozen | `42fe1317df992fedd3f58448108d7ced3d11c5a92c314249dec36356a5848efa` | 17 |
| Observability/HeatBounds | `62b26ae8fd5fd1aedf72a2217e39c9ce404c2c559e9e52ecc1416cb9d34f143c` | 10 |
| Observability/HeatCalculus | `b9d5b7145e6d28542b5692cfc014f8d3868f6cd86809ecae04db5c78a91b3bcb` | 14 |
| Observability/HeatCarleman | `25370b6d28da8a8bd2e85345340bfe224f911efd5ccac5b4d37e8e03a8c76c63` | 2 |
| Observability/HeatCoercive | `f2d96f9bc7da4fc1392a8c0779be698ca16f335d34087c1eb73a9968d65d6aac` | 5 |
| Observability/HeatCompare | `8553674dee0dbb6fff073ed1425c2e03420c9e8bd97b9344d43aacb6e43eeab6` | 6 |
| Observability/HeatConjugate | `ad79365cdcdf0b141728c87d6de403431f470bdc122b8ba5e85daf3d7d396563` | 11 |
| Observability/HeatDecay | `1c05c646468d0cdd837dc26b89c97716b0958796e7b8de8ca552e7c487c5d9f7` | 6 |
| Observability/HeatEndpoint | `8a6c116e5fe52751ee99e48a04a406278532114c173ffd13b1a685efcd72b4ff` | 1 |
| Observability/HeatFamily | `1c4919720773aa1d743c8597a3a5b69353a06a9595ca9d3cec637495c5372df2` | 14 |
| Observability/HeatFlux | `3715ba572864c87ce991bc21196099748fa8fc2a98fa991810150d2fc3b9c7d3` | 17 |
| Observability/HeatGlobal | `f6be0fe1917a8e9e38736ed04bb2f17ab16ab1dd00165feb7119ff4994765d17` | 4 |
| Observability/HeatInterval | `87102e5c6239d19da3bf8cad38a4aaeb2498b2f2085069e1266e0e469e24645e` | 5 |
| Observability/HeatOriginal | `4b6262c9ec189e96548488dab05851863d5c4cbb1bdd33fa31f2f0f7de0710d7` | 7 |
| Observability/HeatPhase | `a8ec4a9433f148406df726b326a9fc5491c637faaaa62675bbfad18c3ade805a` | 17 |
| Observability/HeatPotential | `afc2656bc1340983e2a99c3be4fc4dcd846cd79a1963ad692a625f8ca38a7b40` | 9 |
| Observability/HeatRemainder | `71890b37583fc13d1218a39ce1a6e8d81c75d4d4fb1d1d63c74a54134bd7ae86` | 2 |
| Observability/HeatScale | `9b08f9c993884a3da115eae75e22517a4ea867fd1255093ba38470796f2fb671` | 5 |
| Observability/HeatShift | `8875ee7e9c753289cdbd59324d6044058e99c653001f436bb8cd176bcd974b74` | 7 |
| Observability/HeatSource | `1a22e2df403d130cf04e138ac98cf80cd0bcbb3ed02bb2dc97bc78e33a827419` | 7 |
| Observability/HeatSquare | `71ca2fafa5083ed896d16f7a856477a130f450674c9b16b89b66a32131c193cf` | 10 |
| Observability/HeatTime | `2fac9a5631e097ee077f034ead8472ac345808e62f3f542431c77984d597baca` | 16 |
| Observability/InteriorDrift | `88532c4a37b8065271a52734a7c14dcfa323862411534ccd0afcbfc8152c622a` | 7 |
| Observability/InteriorPair | `77baf122724fc90c0a20627b11368651e456b3b2e3c2e7a0d306be7bcbbfccbe` | 9 |
| Observability/JetFamily | `aa42abcf1d7f52aa426e69abde0c9f64d2f43e0dfb3beafc86d2275fea8c9173` | 7 |
| Observability/JetProduct | `65f7f9bb38c5a199d39916f3236d43d94a9cf65cf08f8cf0d24b089d12217703` | 9 |
| Observability/OpenCylinder | `76084fae2e544c1d1da6c2a9c854a9193aa2b0aedac7e96b05cb79f4dcf7565c` | 1 |
| Observability/PressureDivergence | `ab2bb51ebbb13d5e90da1a68342fc431391e7fe6123d2dfe384e95d79d7c6caf` | 10 |
| Observability/PressureElliptic | `7c09f0bd89a8ece626f395cc1328d559882075f523337c24bf9da3444754447a` | 8 |
| Observability/PressureFamily | `928824143a8932054c971e0257596b45c450f2632e945b2ba592af9e3747626a` | 6 |
| Observability/PressureFlux | `8897f3c39987761f26ef893de24bbb0319a1c1c07a100600ad226db24c3ae89d` | 7 |
| Observability/PressureIdentity | `f106f2f8c2ed81792a5b631b82cfd3c4ef73b10eb0f31d394f6caf4489ebdcd6` | 9 |
| Observability/PressureIntervals | `5da764ec10c34ad472d21dc8550b387f6effb6c04211fedd7bba3855fd99fbd8` | 7 |
| Observability/PressureLocal | `0f24c406783f0a5314568f28789a7a085af1bbbc725c77a55f7ec24d8083da5a` | 6 |
| Observability/PressurePair | `e4796be35de400317514c7cef0e1ea7d54d7f78caad62af42ae38179bb697680` | 5 |
| Observability/PressurePhysical | `2175a9cefde6114443fd7b3b0b10b3c258594fadd0a81ae8c0d4fb19619beae9` | 13 |
| Observability/PressurePrimitive | `cdb2a37065414ddb7c2f0d20e0bf72aa740d376d436346c122a9d2c66a63e38d` | 11 |
| Observability/PressureRemainder | `3ece15c7e1244d16e943c7901fe72718d1b426b51fbe907c4e75c913e3c5daaf` | 2 |
| Observability/PressureShift | `6174a71bf286b94ff33a9f2d2fef466d829db2e76963c7490f481841df85aecd` | 5 |
| Observability/PressureTrace | `1afcc1c4e7af625bb7bd6967ca833ecb1ef595df635a8ed632d0be3b82b65799` | 6 |
| Observability/PressureTransfer | `6f0a31ffd34dbcc9c0ede1c77ef2a0ba4c5ed9242567096df2a6942430c5bde6` | 2 |
| Observability/PressureWeight | `274029dca7201f1d85914b35664128d5e9653deceb50ebb3ed270b677be15bfd` | 14 |
| Observability/RemoveWeights | `71669440c41f677a4ce3052a2877a432d9c512d0797d21c73aa65a451fe6ca1d` | 9 |
| Observability/SpatialWeight | `19a50bec23a8f99fecf8960a8f847b35c9c86455f210ea163ae16a7acb84f8a8` | 5 |
| Observability/StrongEstimate | `58f21a8d7cb7fc5dc0921e691465996cba99b150ff22a5fe7454d666f9a53432` | 3 |
| Observability/SurfaceRotation | `9404cbdc9799a8e7d2850159f0486f14555be7307bafb94e84443389cbb7bade` | 15 |
| Observability/TerminalEstimate | `9123c886612839dfbba3feab353b930cbcb0282da60e2656e44d3513c5b5b1d8` | 3 |
| Observability/TimeWeight | `97773c207844de325947a1efc9ae8829fa81069cef375781f19c6ffecea4640d` | 14 |
| Observability/UniformJet | `46a0241dbf7057d49203d5895e8befbb4274b17fe3acfea4bc3d23cba49fe488` | 15 |
| Observability/UniformSupport | `13371a29adc1dc599764a874597e79d6b21d7d4d24560b56f53931d8980e7168` | 3 |
| Observability/WallJet | `fcddcdfa24ff2a9ffbdf7f89430f08b626658f3373307e63ace2f6ee8fa3e61c` | 6 |
| Observability/WeightedMass | `4bfee851aef9958d8f672562a979a1f80d4808a2b71a3ed8004cd3b04851b75c` | 9 |
| Observability/Weights | `d2cf168b7447cf04bdf90355d2b7ac8dfc08582002b3aadd14495a365bad0d31` | 18 |

</details>
