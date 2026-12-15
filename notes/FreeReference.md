# Prescribing the free trajectory in the tracking theorems

[Manuscript lines 146–168](../paper/main.tex#L146-L168) and [240–253](../paper/main.tex#L240-L253) allow any free Leray–Hopf trajectory as input. Imposing extra regularity here would weaken both results. The theorem `free_iff_tests` in [FreeReference](../NavierStokes/Examples/FreeReference.lean) proves equivalence of two formulations on every interval $[a,b]$ with $a<b$.

## Solenoidal tests alone

Let $u$ specify a spatial $L^2$ class at every time. The predicate `FreeTests` imposes three conditions.

1. The velocity is weakly continuous on the closed interval, belongs to $V$ almost everywhere in time and is square integrable in time together with its weak spatial gradient.
2. Every smooth compactly supported solenoidal test field $X$ in the open space-time cylinder satisfies

   $$
   \iint\left(-u\cdot\partial_t X-(u\otimes u):D X-u\cdot\Delta X\right)=0.
   $$

3. For $s=a$ and almost every $s\in(a,b)$, for almost every $t\in(s,b)$,

   $$
   \|u(t)\|_2^2+2\int_s^t\|\nabla u(r)\|_2^2\,dr\leq\|u(s)\|_2^2.
   $$

The assumptions omit explicit pressure, strong initial continuity, essential boundedness in time and the energy inequality at every later time. There is no extra selection rule. Two weakly continuous representatives equal almost everywhere in time agree everywhere on the closed interval by [WeakOn.eqOn_of_ae_eq](../NavierStokes/Equations/RegularTimes.lean).

## Equivalence

Starting with [Free](../NavierStokes/Equations/Weak.lean), remove pressure with solenoidal tests and restrict the set of energy times. Conversely, [testPressure](../NavierStokes/Examples/DomainAudit.lean) and [pressure_iff](../NavierStokes/Pressure/Recovery.lean) recover a common distributional pressure on the open cylinder. Weak continuity gives $u(t)\in\overline V\subset H$ even at both endpoints.

Fix an admissible $s$ and any $t\in[s,b]$. The function

$$
 A_t(r)=2\langle u(r),u(t)\rangle-\|u(t)\|_2^2
       +2\int_s^r\|\nabla u(q)\|_2^2\,dq
$$

is continuous on $[s,b]$. Nonnegativity of $\|u(r)-u(t)\|_2^2$ and condition 3 give $A_t(r)\leq\|u(s)\|_2^2$ almost everywhere and hence everywhere. Taking $r=t$ proves `energy_of_ae`. Taking $s=a$ gives a uniform bound and, with weak continuity, [strong initial continuity](../NavierStokes/Energy/PhysicalInitial.lean).

The last example in [Statements](../tools/Statements.lean) prescribes the **same** trajectory satisfying all three conditions in Theorems 1.1 and 1.3, with independently chosen controlled initial data. It covers the general and localized $H$ branches of 1.1 and every prescribed direction in 1.3. All three calls recover the given trajectory at every time of $[\tau,T]$. The check is independent of the main proofs and assumes no uniqueness of three-dimensional weak solutions.
