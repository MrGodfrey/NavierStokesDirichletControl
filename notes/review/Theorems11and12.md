# Theorems 1.1 and 1.2 — normal boundary control

The review compared `92ae4388cb86a0b70c2be120eb4d03b3ef1e925e` with [lines 75–222](../../paper/main.tex#L75-L222), Sections 8–9, the iteration lemma in Section 11 and Sections 14–16. The relevant sources remained unchanged at `ae23faeb6533bc7b9d8d346cae86804ccacddf3c`.

## Actual dependencies

| Root | Project constants | Theorem bodies | Modules |
| --- | ---: | ---: | ---: |
| `NavierStokes.boundaryTracking` | 13,596 | 11,298 | 1,157 |
| `NavierStokes.boundaryDensity` | 13,780 | 11,460 | 1,172 |

Lean 4.36.0 traversed private dependencies and generated auxiliaries with `ConstantInfo.getUsedConstantsAsSet`. The second row includes the first. Only `propext`, `Classical.choice` and `Quot.sound` occurred. Neither proof calls an interior main theorem. Theorem 1.1 uses the reverse implication of `boundaryTracking_iff_prepared` with `normal_prepared` and the independent tangential lifting in `Spaces/TangentDensity`. Its proof does not call `BoundaryTracking.normal_dense` or `RampSolutions.switch`. Run `NS_PROOF_DETAILS=1 bash tools/check-proofs.sh` after building to inspect reachable declarations.

## Theorem 1.1

For $d=2,3$, any relatively open nonempty $\Gamma$, $0<\tau<T$ and any prescribed free solution, [Targets](../../NavierStokes/Equations/Targets.lean#L58-L68) permits every datum in $\overline{V_\Gamma}^{L^2}$. Initial normal flux may be nonzero locally. For data in $H$, any nonempty relatively open $\Gamma_0\subseteq\Gamma$ supports a smooth compactly supported control. Only total flux is constrained.

`Control/MixedExistence` and `NormalLimit.fullWeak` recover the momentum equation from a mixed Galerkin limit and select an early strong continuity point in the normal space. `Control/Prepare` lowers the lifting to zero and selects a $V$ state. Both steps fit strictly inside the time budget. For $H$ data the initial free interval suffices. `Free.common_start` selects a common restart. `Strong/RegularWindow` and `BoundaryDirection/Reference` recover the given velocity on a smooth window by local weak–strong uniqueness. Its original continuation is retained.

`Equations/Weak` requires weak continuity, strong initial attainment, square-integrable velocity and weak gradient, a scalar trace with a square-integrable $H^1$ lifting, off-patch vanishing and almost-everywhere zero total flux. The trace equals $g n$ and `NormalControlled.normal_ae` gives normal-space membership. Both integrals in the weak equation must exist. `Momentum.of_sides` recovers a single distributional pressure across joins at matching $L^2$ states.

## Reduction to normal control

1. `BoundaryEntry/Entry` uses extended-domain approximation, two transitions and correction to obtain `smooth_entry_margin_on`. On shrinking windows `smooth_decomposed` and `corrected` retain the homogeneous remainder and cutoff error. `Patch.linear_step` gives tangential error $r\sigma$ and tail error $D_h r\sqrt\sigma$ with constants fixed before the subinterval and datum.
2. `patch_exists` fixes a cutoff in $\Gamma_0$. `Frame` and `Amplitude.leading_pair` use opposite tangential directions with distinct positive odd frequencies and $((1+c)^2-(1-c)^2)/4=c$. `NormalWave.mode_exists` supplies harmonic fields and zero flux. `Family.scalar_wall` absorbs the synthesis error in the slow trace and cancels the tangential velocity exactly. The outward coefficient is $n_{\rm out}\cdot G-\beta/\sqrt\delta$.
3. After `Patch.slow`, `LinearLayer.split` and `Blocks.wave_bounds` give residual $R_1(t/\delta^2)+R_2$. Slow derivatives of $R_1$ cost $O(B)$ in $L^2$. Its wall-distance weighted value costs $O(B\delta)$. The corresponding bounds for $R_2$ are $O(B^2/\sqrt\delta)$ and $O(B^2\sqrt\delta)$. With amplitudes fixed, `SlowSolution.fixed` uses $\sqrt\delta$ as small parameter. Hardy's inequality and `rapid_correction` control the force-free tail. `rapid_wall` restores the weak equation. `fixed_transfer` and `MarginTransfer.normal_entry` each split the tolerance in half and preserve differences in $V$.
4. `trial_momentum` retains self-convection of order $B^4$. For $B\le\varepsilon\delta^{5/2}$ the correction costs $CB$ in the strong norm and $CB\delta$ in energy. The dual remainder costs $CB^2\sqrt\delta$. `Odd.test_bound` uses sign reversal after a phase shift by $\pi$ to gain $\delta^2$ per integration by parts. The oscillations end by $29h/32$, the cutoff is at $59h/64$ and the adjoint test at $15h/16$. `test_correction` normalizes a nonzero error. `test_endpoint` upgrades the bound to $V$.
5. `ChoiceStep` fixes $k=16(m+2)$, $\alpha=1/k$, then $N$, $p=\alpha/(32(N+1))$, $\delta=r^\alpha$ and $\sigma=ch r^{2p}$. With $B=D_h\sqrt r\,\sigma^{-N}$, the errors $D_h r\sqrt\sigma$, $B\delta^{2k}$ and $B^2\sqrt\delta$ have powers at least $1+p$ since $2Np<\alpha/16$. `wall_budget` controls the remaining losses. Compact support is fixed before $m$.
6. `Iteration/Schedule` uses $n=j+N_0$, $h_j=n^{-2}$ and $r_j=e^{-n^{10}}$, with $m_j\to\infty$, $C_{m_j}\le n$ and $np_{m_j}\ge1024$. The total time fits strictly inside the window. Derivatives through order $m_j$ cost at most $h_j$. `wall_series`, `gradient_summable` and `Exhaust.normal_limit` justify the accumulation limit. `normal_tail` and `NormalEntry.track` give equality at every time of $[\tau,T]$.

## Theorem 1.2

`RampSolutions.switch` fixes the projection radius before the incoming velocity. `BoundaryTracking.short` approximates $Py$ from rest at an early strong continuity point with $v\in V$, so $\|v-Py\|_2=\|P(v-y)\|_2$. `Control/RampWork` and `Control/SingleInterval` keep ramp and hold on one solution. Fix the static tolerance $\xi$, load $f$, hold length $s$ and radius $\rho$ before shrinking the ramp length $h$. Average dissipation costs $O(\rho^2/s+\xi^2+s\|f\|_2^2)$. A point in the second half of the hold gives strong $L^2$ continuity, error in $V$ and strict full $H^1$ accuracy.

`reach_near` uses durations $a,b<T/2$ and first drives to zero in $T-a-b$. `normalReach_composes` preserves terminal continuity. `extend_target` retains the actual normal $H^1$ target when available. The zero trace of $u(T)-y$ gives exact equality of Sobolev traces, independently of the representative of the time-dependent control.

## Supplemental checks

The following tests extract exact traces and closed-tail tracking. `integrable_pair` checks that the oscillatory pairing in `BoundaryDirection/TestingError` is almost everywhere the derivative of an absolutely continuous pairing. Thus the generic undefined-integral branch does not weaken the applied estimate. All three checks used only the standard axioms. This review used built objects and excluded oblique controls, controlled references and additional strong-solution assertions.

```lean
import NavierStokes.Theorems.BoundaryDensity
import NavierStokes.Linear.Duality
import NavierStokes.Spaces.TraceUnique
import NavierStokes.Spaces.LinearTrace

open NavierStokes Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace IndependentBA

variable {d : ℕ} (hd : d = 2 ∨ d = 3) {D : Domain d} {Γ Γ₀ : Set (Point d)}
    (hΓ : D.IsPatch Γ) {x y : D.Velocity} {τ T η : ℝ}

include hd hΓ in
theorem exactWall (hx : x ∈ closure (D.VGamma Γ)) (hy : y ∈ D.VNormal Γ)
    (hT : 0 < T) (hη : 0 < η) :
    ∃ (g : ℝ → D.Wall ℝ) (u : ℝ → D.Velocity),
      D.NormalControlled Γ x g u 0 T ∧ u 0 = x ∧ ContinuousWithinAt u (Icc 0 T) 0 ∧
      ContinuousWithinAt u (Icc 0 T) T ∧ ‖u T - y‖ < η ∧
      u T - y ∈ D.V ∧ (∃ H, D.HasGrad (u T - y) H ∧
        ‖WithLp.toLp 2 (u T - y,H)‖ < η) ∧ u T ∈ D.VNormal Γ ∧
      (∀ h, D.HasTrace (u T) h ↔ D.HasTrace y h) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c,u,hu,hc,hl,hH⟩ := boundaryDensity d hd D Γ hΓ T hT x hx y
    (D.VNormal_subset_L2Gamma Γ hy) η hη
  obtain ⟨hz,hs⟩ := hH hy
  have htr : ∀ h, D.HasTrace y h → D.HasTrace (u T) h := by
    intro h hh
    simpa using hz.2.zero_trace.add hh
  obtain ⟨hy',h,hh,ho,hn⟩ := hy
  have hdiv : D.DivFree (u T) := by
    have hh' := (D.solenoidal _).add_mem (D.divFree_of_mem_H hz.1) hy'
    rwa [sub_add_cancel] at hh'
  refine ⟨c,u,hu,hu.initial,hu.strong_initial,hc,hl,hz,hs,
    ⟨hdiv,h,htr h hh,ho,hn⟩,fun r => ⟨fun hr => ?_,htr r⟩⟩
  rw [hr.unique (htr h hh)]
  exact hh

include hd hΓ in
theorem anyReference (hx : x ∈ D.H) (hΓ₀ : D.IsPatch Γ₀) (hs : Γ₀ ⊆ Γ)
    (hτ : 0 < τ) (hT : τ < T) (v : ℝ → D.Velocity)
    (hv : D.LerayHopf (v 0) 0 v 0 T) :
    ∃ (g : ℝ → D.Wall ℝ) (u : ℝ → D.Velocity),
      D.NormalControlled Γ x g u 0 T ∧ D.SmoothBoundaryControl Γ₀ 0 τ g ∧
      (∀ t, D.OffPatchZero Γ₀ (g t)) ∧
      (∀ t, t ≤ 0 ∨ τ ≤ t → g t = 0) ∧
      u 0 = x ∧ u τ = v τ ∧ u T = v T ∧ EqOn u v (Icc τ T) ∧
      (∀ᵐ t ∂timeMeasure 0 T, u t ∈ D.VNormal Γ) ∧
      ∃ p : D.Pressure 0 T, Domain.Momentum u 0 p := by
  obtain ⟨c,u,hu,hc,ht⟩ := (boundaryTracking d hd D Γ hΓ τ T hτ hT x v hv).2 hx Γ₀ hΓ₀ hs
  refine ⟨c,u,hu,hc,hc.off_patch,fun t h => hc.zero_outside ?_,hu.initial,
    ht τ (left_mem_Icc.mpr hT.le),ht T (right_mem_Icc.mpr hT.le),
    fun _ h => ht _ h,hu.normal_ae,hu.momentum⟩
  intro hh
  exact h.elim (fun h' => hh.1.not_ge h') (fun h' => hh.2.not_ge h')
#print axioms exactWall
#print axioms anyReference
end IndependentBA

open NavierStokes MeasureTheory
open scoped RealInnerProductSpace

namespace IndependentBA
open Linear
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ} {x y : V} {f d e : ℝ → H} {w u : ℝ → V}
    {B C : ℝ → V →L[ℝ] H}

theorem integrable_pair (h : Dual i a b B C) (hab : a ≤ b)
    (hw : Solution i B a b x f w d) (hu : Solution i C a b y 0 u e) :
    Integrable (fun t => ⟪f t,i (u (reflect a b t))⟫) (timeMeasure a b) := by
  have hs := (Energy.ac_inner_paths (hw.strong.ac hab) (hu.reflected_ac hab)).intervalIntegrable_deriv
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hs
  exact hi.congr (h.deriv_pairing hab hw hu)

#print axioms integrable_pair
end IndependentBA
```
