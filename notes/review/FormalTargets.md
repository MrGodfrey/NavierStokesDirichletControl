# Early review of the four propositions and time concatenation

At `1bf67b20e95ef1e3cc0b197723fbceeb450b3de6`, the four declarations in [Targets](../../NavierStokes/Equations/Targets.lean) defined propositions. Their types matched the [paper](../../paper/main.tex). This historical review concerned definitions. The [delivery review](Delivery.md) covers the subsequent proof terms.

Lean 4.36.0 inspected existing objects for the following sources. All 147 named declarations used at most `propext`, `Classical.choice` and `Quot.sound`. The check did not rebuild dependencies.

| Module | Blob prefix | Declarations |
|---|---|---:|
| Spaces/Domain | `7d0afcf8b2` | 19 |
| Spaces/Sobolev | `a85678554e` | 21 |
| Spaces/Trace | `146a3807c4` | 30 |
| Spaces/ClosedGraph | `4b2fa1142f` | 10 |
| Equations/Weak | `0e76071ce6` | 18 |
| Equations/Targets | `06152a63d5` | 9 |
| Equations/Rest | `833a092079` | 18 |
| Iteration/Path | `72564c0398` | 12 |
| Iteration/Integral | `b7668dca66` | 10 |

## Reading the quantifiers

- Lines 71–153 and 226–244 allow a smooth bounded connected domain in dimension two or three. Nonempty relatively open patches and interior open sets are arbitrary. The scalar pressure is common to all components. The tested integrand $-u_i\phi_t-\sum_j u_i u_j\partial_j\phi-u_i\Delta\phi-f_i\phi$ integrates to $p(\partial_i\phi)$, with both integrations defined.
- Interior gradient tests enforce divergence freedom. Ambient tests add the weak zero normal trace for $H$. The space $V$ also requires $H^1_0$. The initial space $L^2_\gamma$ uses the closure of $V_\Gamma$ before the proof of equality with the normal closure. The wall measure uses Hausdorff factors $1$ for curves and $\pi/4$ for surfaces. Weak derivatives live on the open domain. The gradient graph is closed for Banach-valued data. The full $H^1$ graph norm is needed for strong estimates because the ordinary subtype inherits the bulk $L^2$ norm.
- Theorem 1.1 (158–168) covers every $L^2_\gamma$ datum and free trajectory. For each $H$ datum and nonempty relatively open $\Gamma_0\subseteq\Gamma$ it permits a new smooth control with compact wall support in $(0,\tau)\times\Gamma_0$. Normal trajectories have zero force, total zero flux and an $H^1$ lifting of the scalar trace. Both branches agree at every time of $[\tau,T]$.
- Theorem 1.2 (206–217) requires strong terminal continuity and strict $L^2$ error at every prescribed positive time. For $V_{\Gamma,n}$ targets the same trajectory gives strict full $H^1$ error in $V$. This fixes the velocity trace independently of the choice of $g(T)$.
- Theorems 1.3 and 1.4 (238–266) quantify the unit direction before the control region. A smooth real control of compact support in the indicated open cylinder produces force $\zeta e$. Tracking covers the given closed tail. Density gives strict $L^2$ error for all $H$ targets and strict $H^1$ error for $V$ targets. Leray–Hopf energy is required from the initial time and almost every subsequent starting time, with no global uniqueness assumption.

## Endpoint and summability checks

`Rest` treats zero initial and target data or agreement from the reference initial state. `Iteration/Path` covers $(0,t_\infty)$ by disjoint $(t_j,t_{j+1}]$. Matching traces and a uniform bound $h_j\to0$ ensure continuity at all joins. `Iteration/Integral` requires summable squared norms and, for integral identities, summable absolute integrals. Opposite values $\pm h_j^{-1}$ on two halves would give zero integral on every piece but divergent total absolute integral. Integration by parts retains $-\phi(0)u(0)$ because the final tail vanishes. The velocity may be continuous in $H^1$ while its time derivative is only $L^2$-valued.

At this stage the trace theorem, density identities, pressure recovery and PDE concatenation required separate proofs. See [DefinitionAudit](DefinitionAudit.md) and [Join](Join.md). The nine historical checks below cover the ball, nonempty patches and interior controls, endpoint uniqueness, normality, nondegenerate derivatives and support. A nonempty wall support on its own does not establish nonzero control in the surface norm.

## Independent Lean checks at the reviewed revision

```lean
import NavierStokes.Spaces.ClosedGraph
import NavierStokes.Equations.Rest
import NavierStokes.Iteration.Integral

open NavierStokes
open NavierStokes.Domain
open NavierStokes.Iteration.Schedule
open Set Filter MeasureTheory
open scoped Topology ContDiff Distributions RealInnerProductSpace
noncomputable def checkUnitBall (d : ℕ) : Domain d where
  carrier := Metric.ball 0 1
  isOpen := Metric.isOpen_ball
  connected := (convex_ball _ _).isConnected (Metric.nonempty_ball.mpr zero_lt_one)
  bounded := Metric.isBounded_ball
  normal := id
  charts := by
    intro x _
    let ρ : Point d → ℝ := fun y => ‖y‖ ^ 2 - 1
    refine ⟨univ, ρ, isOpen_univ, mem_univ _,
      ((contDiff_id.norm_sq ℝ).sub contDiff_const).contDiffOn, ?_, ?_⟩
    · intro y _
      rw [Metric.mem_ball, dist_zero_right]
      unfold ρ
      constructor <;> intro h <;> nlinarith [norm_nonneg y]
    · rintro y ⟨_, h⟩
      rw [frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at h
      have hg : HasGradientAt ρ ((2 : ℝ) • y) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert ((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.sub_const (1 : ℝ)) using 1
        · rfl
        ext z
        simp [two_smul, innerSL_apply_apply]
      rw [hg.gradient]
      refine ⟨by simp [ρ,h], ?_, ?_⟩
      · exact smul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero))
      · rw [norm_smul, h, mul_one, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
          inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
        rfl

theorem endpointCheck {d : ℕ} {D : Domain d} {T : ℝ} (hT : 0 < T) (u : D.Path)
    (hu : D.WeakOn u 0 T) (h : ∀ t ∈ Ioo 0 T, u t = 0) : u T = 0 := by
  have hc := (hu (u T) T ⟨hT.le,le_rfl⟩).mono Ioo_subset_Icc_self
  have ht : T ∈ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact ⟨hT.le, le_rfl⟩
  have hh := hc.mem_closure ht (t := {(0 : ℝ)}) (by
    intro t h₁
    simpa using (show ⟪u t, u T⟫ = 0 by rw [h t h₁, inner_zero_left]))
  simpa using hh
#print axioms checkUnitBall
#print axioms endpointCheck

theorem patchCheck {d : ℕ} (hd : 0 < d) :
    (checkUnitBall d).IsPatch (frontier (checkUnitBall d).carrier) := by
  refine ⟨?_, univ, isOpen_univ, (inter_univ _).symm⟩
  refine ⟨axis (⟨0,hd⟩: Fin d), ?_⟩
  change _ ∈ frontier (Metric.ball (0 : Point d) 1)
  rw [frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_zero_right]
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

theorem controlCheck {d : ℕ} {D : Domain d} {ω₀ : Set (Point d)}
    (ho : D.IsInteriorControl ω₀) {a b : ℝ} (hab : a < b) :
    ∃ ζ, InteriorControl ω₀ a b ζ ∧ ζ ≠ 0 := by
  obtain ⟨y, hy⟩ := ho.1
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hab
  let z := (t,y)
  have hz : z ∈ Ioo a b ×ˢ ω₀ := ⟨ht,hy⟩
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_Ioo.prod ho.2.1).mem_nhds hz)
  let f : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨⇑f, ⟨f.contDiff, f.hasCompactSupport, ?_⟩, ?_⟩
  · rw [f.tsupport_eq]
    exact hsub
  · intro hf
    have h₁ := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    rw [hf, Pi.zero_apply] at h₁
    exact zero_ne_one h₁
#print axioms patchCheck
#print axioms controlCheck

theorem weakCheck {d : ℕ} {D : Domain d} {a b : ℝ} (hab : a < b)
    {u v : D.Path} (hu : D.WeakOn u a b) (hv : D.WeakOn v a b)
    (he : u =ᵐ[timeMeasure a b] v) : EqOn u v (Icc a b) := by
  have h' : u =ᵐ[volume.restrict (Icc a b)] v := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact he
  intro t ht
  let z := u t - v t
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne
    (show (fun s => ⟪u s, z⟫) =ᵐ[volume.restrict (Icc a b)] fun s => ⟪v s, z⟫ by
      filter_upwards [h'] with s hs
      rw [hs]) (hu z) (hv z) ht
  have hz : ⟪z,z⟫ = 0 := by
    change ⟪u t - v t, z⟫ = 0
    rw [inner_sub_left, sub_eq_zero]
    exact heq
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem normalCheck {d : ℕ} {D : Domain d} {a b : ℝ} {x : D.Velocity}
    {u : D.Path} {g : ℝ → D.Wall ℝ} {Γ : Set (Point d)}
    (h : D.NormalControlled Γ x g u a b) : ∀ᵐ t ∂timeMeasure a b, u t ∈ D.VNormal Γ := by
  filter_upwards [h.admissible, h.off_patch, h.normal] with t had hoff hn
  obtain ⟨z, ht, hz⟩ := hn
  refine ⟨had.1, z, ht, ?_, ?_⟩
  · filter_upwards [hz, hoff] with y he h₀
    intro hy
    rw [he, h₀ hy, zero_smul]
  · filter_upwards [hz,D.ae_boundary] with y he hS
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,D.normal_unit hS, one_pow,mul_one]
#print axioms weakCheck
#print axioms normalCheck

theorem phaseCheck {d : ℕ} {D : Domain d} {a b : ℝ} {z : SpaceTime d}
    (hz : z ∈ D.cylinder a b) (i : Fin d) :
    ∃ φ : D.Test a b, dt φ z = 1 ∧ dx i φ z = 1 := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((D.cylinder a b).isOpen.mem_nhds hz)
  let f : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let L : SpaceTime d →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Point d) +
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Point d))
  have hts : tsupport (fun y => f y * L y) ⊆ D.cylinder a b := by
    refine tsupport_mul_subset_left.trans ?_
    rw [f.tsupport_eq]
    exact hsub
  let φ : D.Test a b := ⟨_, f.contDiff.mul L.contDiff, f.hasCompactSupport.mul_right, hts⟩
  have he : ⇑φ =ᶠ[𝓝 z] ⇑L := by
    filter_upwards [f.eventuallyEq_one] with x hx
    change f x * L x = L x
    rw [hx,Pi.one_apply,one_mul]
  have hd (v : SpaceTime d) : (TestFunction.lineDerivCLM ℝ v φ : D.Test a b) z = L v := by
    rw [TestFunction.lineDerivCLM_apply_of_le le_top, he.lineDeriv_eq,
      L.hasFDerivAt.differentiableAt.lineDeriv_eq_fderiv, L.hasFDerivAt.fderiv]
  refine ⟨φ, ?_, ?_⟩
  · unfold dt
    rw [hd]
    simp [L]
  · unfold dx
    rw [hd]
    change (0:ℝ) + (axis i) i = 1
    simp [axis]
#print axioms phaseCheck

theorem wallCheck {d : ℕ} {D : Domain d} {a b : ℝ}
    {Γ : Set (Point d)} (hΓ : D.IsPatch Γ) (hab : a < b) :
    ∃ w : SpaceTime d → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      D.wallSupport w ⊆ Ioo a b ×ˢ Γ ∧ (D.wallSupport w).Nonempty := by
  obtain ⟨⟨y,hy⟩, U, hU,rfl⟩ := hΓ
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hab
  let z := (t,y)
  have hz : z ∈ Ioo a b ×ˢ U := ⟨ht,hy.2⟩
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_Ioo.prod hU).mem_nhds hz)
  let f : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨⇑f, f.contDiff, f.hasCompactSupport, ?_, z, subset_closure ?_⟩
  · have h : D.wallSupport f ⊆ tsupport f :=
      closure_mono (fun _ hx => hx.2)
    have hS : D.wallSupport f ⊆ Prod.snd ⁻¹' frontier D.carrier :=
      closure_minimal (fun _ hx => hx.1) (isClosed_frontier.preimage continuous_snd)
    rw [f.tsupport_eq] at h
    intro p hp
    exact ⟨(hsub (h hp)).1, hS hp, (hsub (h hp)).2⟩
  · refine ⟨hy.1, ?_⟩
    rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]
    exact one_ne_zero

theorem wallTailCheck {d : ℕ} {D : Domain d} {a b t : ℝ} {Γ : Set (Point d)}
    {g : ℝ → D.Wall ℝ} (h : D.SmoothBoundaryControl Γ a b g)
    (ht : t ∉ Ioo a b) : g t = 0 := by
  obtain ⟨w,_,_,hs,hg⟩ := h
  apply Lp.ext
  filter_upwards [hg t, D.ae_boundary, Lp.coeFn_zero ℝ 2 D.surface] with y hy hS h₀
  rw [hy,h₀]
  exact Classical.byContradiction fun hn => ht (hs (show (t,y) ∈ D.wallSupport w from
    subset_closure ⟨hS, hn⟩)).1
#print axioms wallCheck
#print axioms wallTailCheck
```
