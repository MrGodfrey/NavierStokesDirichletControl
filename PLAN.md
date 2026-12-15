# Proof plan and revisions

The initial plan of 14 December 2026 organized the work by mathematical dependencies. It used the four theorem statements in the [paper](paper/main.tex) as fixed targets. The [scope](BRIEF.md) records their quantifiers. The [proof guide](notes/AuthorGuide.md) describes the resulting implementation.

## Dependency order

1. **Analysis.** Fix Euclidean coordinates, volume measure, weak derivatives and representatives at each time. Distinguish the weak normal trace from the Sobolev trace and $H^1_0$ from $H^1$. Establish the distributional equation, pressure recovery, energy inequality, compactness, strong intervals and concatenation of weak solutions.
2. **Vector control.** Combine harmonic approximation, transport, mean slip and oscillating layers. Prove the modified energy estimate for the remainder. For tracking, establish quantitative observability and the cost of localized linear controls.
3. **Scalar approximation.** Cancel line integrals in the plane. In three dimensions, treat translations, torque and compact symmetric stresses. Preserve the first-order layer torque in the axially symmetric case. Transfer the estimates, data and force by an orthogonal map. This gives Theorem 1.4.
4. **Exact tracking.** Select shrinking time intervals and error tolerances. Sum the smooth controls, verify energy and momentum through the accumulation point and prove dimension-specific gains. The common scalar approximation brings the state into the neighborhood needed for 1.3.
5. **Normal boundary control.** Obtain smooth vector boundary data from an enlarged domain. Replace them by normal data and iterate on a fixed subpatch. General initial velocities require a short preparation, while homogeneous data admit smooth localized controls. This gives 1.1. Use a short free trajectory, the Leray projection, a change of trace and an adjustment of waiting time for 1.2.
6. **Verification.** Check the statements against the manuscript, compile the complete import tree with locked dependencies, inspect proof terms and replay declarations in a fresh environment.

## Changes during development

- Fix a short final motion from rest first and select its stability radius before the initial near-zero motion. This removes the intermediate null control from the approximation step of Section 7. The linear control estimate of Section 11 remains necessary.
- Use orthogonal projection onto a scaled graph for smoothing and integrate a weighted energy inequality before the first possible contact with the threshold. The finite-dimensional and full-space arguments require separate domains.
- Use integer wave vectors and polynomial amplitudes for the compact stress in three dimensions. Separate the planar construction and retain distinct temporal frequencies.
- Check the numerical schedule and the stress algebra before assembling the PDE estimates. The [early review](notes/review/Startup.md) identifies hypotheses that were still outstanding at that stage.

The [verification report](state/acceptance.md) gives the final evidence for all four results.
