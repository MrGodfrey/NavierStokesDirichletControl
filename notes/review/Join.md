# Concatenating weak solutions and reducing the two density statements

At `b0e11d099d304d85e3fa1e09c4eef07a58f18a4c`, the review checked 204 declarations from existing objects in the pressure, translation, concatenation and density modules. Their axioms were limited to `propext`, `Classical.choice` and `Quot.sound`.

## A single pressure and the energy inequality

[Pressure/Evolution](../../NavierStokes/Pressure/Evolution.lean) relates momentum to pressure recovery for $u\in L^2_t L^2_x$ and continuous space-time force. This covers zero force and scalar smooth controls in a fixed direction. Arbitrary $V'$ loads require separate treatment. `ResidualPieces` and `Residual` justify both integrations and the continuous linear residual.

For a solenoidal test cut off near the join $c$, `Split` eliminates the two pressures separately. With residual $A$ and moving pairing $B$, `Multiply` gives $\int\chi A=\int\chi'B$. Uniform boundedness and strong continuity of the test make $B$ continuous. Since $\int\chi'=0$, subtract $B(c)$ to bound the remainder by $2C\sup_{|t-c|\le\delta}|B(t)-B(c)|$. This yields a single pressure across the join without endpoint values or compatible gauges. For a degenerate interval the pressure of the other interval suffices.

`JoinPath` uses the left velocity at the junction and equality of the two $L^2$ traces. `JoinEnergy` splits work and dissipation over $(s,c]$ and $(c,t]$, cancelling the common mass. It also retains the almost-everywhere restart inequality. `JoinClasses` combines the scalar trace liftings, support and flux. Strong terminal continuity in `join_terminal` requires a positive last duration. `ShiftTest` translates pressure by transposing the inverse test translation. `JoinControl` adds the two smooth controls, preserving the fixed direction and closed support in the open cylinders. Smooth boundary controls use ambient extensions with support measured along the wall.

## Conditional deductions at this revision

[BoundaryDensity](../../NavierStokes/Equations/BoundaryDensity.lean) chooses a switching tolerance before approaching $P_{\overline V}y$ from zero. After finding the switching duration, it fills the remaining time by tracking zero. The earlier reduction required 1.1, 1.3 and `RampSolutions`. The only use of 1.3 was local free existence from $V$. The [later proof](BoundaryImplication.md) supplies this independently. Density derived from 1.1 cannot be used to prove 1.1 itself.

[InteriorDensity](../../NavierStokes/Equations/InteriorDensity.lean) reduces the claim to 1.3 and recovery of $V$ targets at arbitrarily early positive times of a free solution. Reach rest during $T-t$ and track the selected free trajectory over the final interval. `extend_target` treats stronger targets directly, retaining the two strict errors for the same trajectory. See [InteriorImplication](InteriorImplication.md) for this argument and [InteriorDependencies](InteriorDependencies.md) for the direct proof used in the final theorem.

## A possible shorter recovery argument

The early reduction at line 78 did not use exact equality of the initial datum with $y$. One could approximate $y$ in $V$ by a smooth compactly supported solenoidal field $z$. Test a free solution from $z$ against this fixed field times a temporal test. The initial energy bound gives
$$
\tfrac12\|u(t)-z\|_2^2+\int_0^t\|\nabla(u-z)\|_2^2
\le\int_0^t\left(\langle\Delta z,u-z\rangle
-\sum_{i,j}\int_\Omega u_i u_j\,\partial_j z_i\right)\,ds.
$$
Strong initial continuity and cancellation of self-convection make the right side $o(t)$. Averaging gives an early $V$ time near $z$, then the triangle inequality returns to $y$. This suggestion requires $H^1$ density, the static test identity and the selection argument.
