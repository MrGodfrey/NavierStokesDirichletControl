# Distributional pressure recovery

At `4040c723c1115c5a3b4a114a5a1e4ff1af890323`, [Recovery](../../NavierStokes/Pressure/Recovery.lean#L50-L118) establishes `pressure_iff`. For arbitrary distributions $R_i$ on $(a,b)\times\Omega$, a scalar distribution $p$ with $R_i(\phi)=p(\partial_i\phi)$ exists exactly when $\sum_i R_i(X_i)=0$ for **every** compactly supported smooth space-time field with zero spatial divergence. The construction uses openness and connectedness of the domain. Simple connectivity, endpoint gauges and time integrability of pressure are unnecessary. Applications supply positive interval length.

The residual in [Weak](../../NavierStokes/Equations/Weak.lean#L42-L68) is
$$
R_i(\phi)=\iint\left(-u_i\partial_t\phi-\sum_j u_i u_j\partial_j\phi-u_i\Delta\phi-f_i\phi\right).
$$
Thus $R_i=-\partial_i p$. When gluing intervals, weak continuity cancels the endpoint terms for solenoidal tests. A single recovered pressure may differ from earlier choices by distributions in time. Applying the equivalence still requires spatial integrability almost everywhere in time, integrability of the spatial integral, continuity and linearity of the residual, and the solenoidal identity.

## Construction

1. `Parametric`, `Segment` and `SegmentFTC` integrate $(y-c)_i f(t,x-s(y-c))g(t,y)$ over $\overline B(c,r)\times[0,1]$. Divergence gives minus the derivative in $s$. In `LocalInverse` the difference $S(f,\rho)-S(\rho,f)$ cancels the final terms after extending by zero before reflecting $y\mapsto x+c-y$. For unit mass $\rho$ the divergence is $f(t,x)-\rho(x)\int f(t,y)\,dy$.
2. `Support` retains the compact time projection and spatial support in $\overline B(c,2r)\subset B(c,3r)$. `Bounds.solve_bound` bounds order $k$ by $2r\,2^k B_k|\overline B(c,r)\times[0,1]|$ times the input norm through order $k$, where $B_k$ controls the fixed density. `Linear` and `TestInverse` pass from fixed compact supports to the test function space.
3. `Mass` proves $\int\partial_i\phi(t,y)\,dy=0$ for each time. `Projection` and `Transfer` lift $(\rho-\sigma)\int\phi$. `LocalDomain.shared_density` supplies a common density on overlaps. [Chain](../../NavierStokes/Pressure/Chain.lean#L60-L138) transports mass along finite chains of balls to one reference ball by connectedness.
4. `Localize`, `Spaces.Partition` and `GlobalInverse` partition each compact support into finitely many pieces. `split_mass` uses integrability on every piece. Summing with the same reference density gives divergence $\phi-\rho_A\int\phi$ without a zero-mean condition on individual pieces.
5. The choice `select` may depend on the support. `SolenoidalTests.congr_div` identifies scalar actions of lifts with equal divergence. `TestFunction.limitCLM` assembles a continuous distribution, `recovered_div` uses zero slice mass and `recovered_dx` tests one coordinate.

## Related density argument proposed at this stage

[Trace](../../NavierStokes/Spaces/Trace.lean#L102-L120) tests against ambient gradients to capture the weak zero normal trace. Interior gradients alone capture divergence. On an annulus $e_\theta/r$ is orthogonal to all rotated gradients of compactly supported scalar functions, yet pairs nontrivially with a suitable compactly supported $\chi(r)e_\theta$.

For $H$ density, displace inward by $\Phi_\delta=I+\delta W$ with smooth compactly supported $W$. Boundary charts, `Spaces.Surface.normal_continuousOn` and compactness give $\Phi_\delta(\overline\Omega)\Subset\Omega$, $\|D\Phi_\delta\|\le2$ and $|x-x'|\le2|\Phi_\delta(x)-\Phi_\delta(x')|$. Choose a normalized bump of radii $\varepsilon/2,\varepsilon$ with $0<\varepsilon\le\delta$ small enough to retain interior support. Set
$$
K(y,x)=\rho(y-\Phi_\delta(x)),\qquad U(y)=\int_\Omega K(y,x)D\Phi_\delta(x)u(x)\,dx .
$$
The chain rule and ambient gradient condition give $\operatorname{div}U=0$. Column integrals are one. All contributing points in a row lie within $4\varepsilon$ of one another, giving a row bound $8^d$ and $\|U\|_2\le2\sqrt{8^d}\|u\|_2$. Kernel localization and $D\Phi_\delta\to I$ give weak convergence on smooth tests, then on $L^2$ by density. Weak closure of a closed linear subspace yields strong density in $H$. Density in $V$ needs a separate [argument](VDensity.md).

## Recorded checks

The review compared source files with the commit and imported existing objects for 16 pressure modules and `Spaces.Partition`. Among 134 named public declarations only `propext`, `Classical.choice` and `Quot.sound` appeared. `Pressure.Convection` and `ConvectionTime` were outside this dependency chain. This was an import check, with no main theorem certification.

## Standalone Lean checks

```lean
import NavierStokes.Pressure.Recovery
open NavierStokes NavierStokes.Pressure MeasureTheory
open scoped Distributions ContDiff RealInnerProductSpace
variable {d : ℕ} {D : Domain d} {a b : ℝ}
theorem gauge_compare (A : Cell D) {p q : D.Pressure a b}
    (h : ∀ i ψ, p (Domain.dx i ψ) = q (Domain.dx i ψ))
    {φ : D.Test a b} (hm : ∀ t, sliceMass φ t = 0) : p φ = q φ := by
  have he : divTest (select A φ) = φ := by
    apply TestFunction.ext
    intro z
    rw [select_div, hm, mul_zero, sub_zero]
  rw [← he]
  simp only [divTest, map_sum, h]

theorem momentum_bridge {R : Fin d → D.Test a b →L[ℝ] ℝ} {u : D.Path} {f : Force d}
    (hi : ∀ i (φ : D.Test a b), ∀ᵐ t ∂timeMeasure a b,
      Integrable (Domain.tested u f i φ t) D.bulk)
    (ht : ∀ i (φ : D.Test a b), Integrable
      (fun t => ∫ x, Domain.tested u f i φ t x ∂D.bulk) (timeMeasure a b))
    (he : ∀ i (φ : D.Test a b),
      (∫ t, ∫ x, Domain.tested u f i φ t x ∂D.bulk ∂timeMeasure a b) = R i φ) :
    (∃ p : D.Pressure a b, Domain.Momentum u f p) ↔ SolenoidalTests R := by
  rw [← pressure_iff]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,fun i φ => (he i φ).symm.trans (hp i φ).2.2⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,fun i φ => ⟨hi i φ,ht i φ,(he i φ).trans (hp i φ)⟩⟩
#print axioms gauge_compare
#print axioms momentum_bridge
```
