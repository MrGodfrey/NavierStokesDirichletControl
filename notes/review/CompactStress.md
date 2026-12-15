# Compactly supported stress in three dimensions

At `3c3d958c1623b1f3d922dad644de2adf57cacb18`, [BoxLemma.lean](../../NavierStokes/Stress/BoxLemma.lean), lines 33–44, proves `BoxVolume.compactstress` with the moments, pressure sign and uniform frequency bound in [the paper](../../paper/main.tex), lines 2979–3015, 3028–3038 and 3211–3291. The review compared 29 source modules with the commit. It used existing objects and inspected 325 named declarations, all within the standard three axioms. The independent checks below unpack the conclusion pointwise.

## Constructing the stress

All module names here refer to `NavierStokes/Stress`. `SmoothSpaceTime` uses spatial directions $(0,e_i)$ on Euclidean space-time. Indices start at zero in Lean. `BoxCompact` and `SmoothCutoff` enclose the finite family of supports in one compact subset of the open cylinder $I\times Q$, fixed before $N$. Only $Q\subseteq G$ is needed.

For each $t\in I$, `BoxBalance.ZeroMoments` requires
$$
\int_G[(b_1-\lambda x_2)g_1+(b_2+\lambda x_1)g_2]\,dx=0
$$
for every horizontal rigid motion. This gives two zero means and $\int x_1g_2=\int x_2g_1$. `BoxVolume` and `BoxSlice` justify integrability and Fubini for each slice, including the weighted moments. Compact support permits extension by zero.

The coordinate operators in `BoxPrimitive` satisfy $\partial_iT_i=1-P_i$, where $P_i=\chi_i\int_i$ and $\int\chi_i=1$. Their corrections vanish beyond the inner closed box. The divergence of $B=(T_1,T_2P_1,T_3P_2P_1)$ equals $1-P_3P_2P_1$. `BoxStress.balance_three` begins with $-2g_1,-2g_2$. The third component restores both missing rotation conditions by derivatives of unit-mass lifts. For $R_{ik}=B_k f_i$ and $H_{ijk}=B_k(R_{ji}-R_{ij})$, put $T_{ijk}=(H_{ijk}+H_{kij}-H_{jki})/2$. Antisymmetry in the last indices preserves row divergence, while $T_{ijk}-T_{jik}=H_{ijk}$ makes $M_{ij}=R_{ij}+\partial_kT_{ijk}$ symmetric.

## Waves and pressure

The nine vectors $u_l=(\xi_{l,3}\xi_l',-|\xi_l'|^2)$ give $\sum u_l\otimes u_l=36I$ and $\sum m_l u_l\otimes u_l=M$. With $\alpha_{kl}=m_k/2+\mathbf1_{k=l}\chi$ and $\rho=\chi^2+\sum m_k^2/4$, summing in $k$ gives $\rho+\chi m_l$. Since $\chi M=M$, the principal tensor is $M+36\rho I$. The sine and cosine partners yield 162 real waves. Distinct positive time frequencies are needed for all real indices in subsequent averaging.

For $\psi=N^{-2}\alpha_{kl}\cos(N\xi_l\cdot x)$ and its sine partner, `Potential` and `SmoothBalance` set $P=\nabla(-\partial_3\psi)+e_3\Delta\psi$. The odd terms cancel in the sum of tensor squares. The remainder is $\mathcal R_N=N^{-2}B+N^{-4}C$ with fixed $B,C$. The mean force is $\frac12(P\cdot\nabla)P-\frac14\nabla|P|^2$. The pressure gradient on the left and the vertical force and error on the right use
$$
p_c=\tfrac14\sum_j|P_j|^2-18\rho,\quad
F=g_3+\tfrac12(\operatorname{div}M)_3,\quad E_N=\tfrac12\operatorname{div}\mathcal R_N.
$$
The shift differentiates the full variable $\rho$. In `BoxVertical`, $\phi=-\partial_3\psi$ and $H=\Delta\psi$ give $\Delta\phi=-\partial_3 H$, zero spatial mean of $\phi$ and vanishing boundary derivatives by compact support. This constructs the potential directly.

For fixed input, `SmoothRemainder` bounds derivatives through order $k$, including mixed time derivatives, by $A_kN^{-2}$ for every real $N\ge1$. Changing the normalized input in the two-scale lemma requires separate uniform estimates on the primitives, cutoffs and tensors. Rescaling a single fixed family via `uniform_scaled` alone cannot supply them. The planar variant also has separate applications.

## Independent checks at the reviewed revision

```lean
import NavierStokes.Stress.BoxLemma
open NavierStokes.Stress NavierStokes.Stress.BoxVolume
open Smooth Set MeasureTheory
open scoped ContDiff
abbrev S := SpaceTime 3
abbrev J := WaveIndex (Fin 9)

example : Fintype.card J = 162 := by simp [J, WaveIndex]
noncomputable def partialX (i : Fin 3) (f : S → ℝ) (z : S) :=
  fderiv ℝ f z (0, EuclideanSpace.single i 1)

theorem raw_balance {K : Set S} {G : Set (Space 3)}
    {g : Fin 3 → Smooth S} {w : StressFamily S (Fin 3) J}
    (h : NormalizedFamily G K 2 g w) (N : ℝ) (hN : 1 ≤ N) (i : Fin 3) (z : S) :
    (g i).val z + (∑ l, (((1 / 2 : ℝ) * ∑ j, (w.P N l j).val z *
      partialX j (w.P N l i).val z) - (1 / 4 : ℝ) *
      partialX i (fun p => ∑ j, ((w.P N l j).val p)^2) z)) +
      partialX i (w.p N).val z =
    (if i = 2 then w.F.val z else 0) + (w.err N i).val z := by
  have he := congrArg (ev z) (h.balance N hN i)
  simp only [map_add, map_sum (ev z), meanForce, map_sub, map_smul, smul_eq_mul, map_mul,
    apply_ite (ev z), map_zero] at he
  have hs (l : J) : (∑ j, w.P N l j ^ 2).val =
      (fun p => ∑ j, ((w.P N l j).val p)^2) := by
    funext p
    change ev p (∑ j, w.P N l j ^ 2) = _
    simp only [map_sum, map_pow]
    rfl
  simp only [spatialAxes_apply, hs] at he
  exact he
#print axioms raw_balance

theorem raw_vertical {K : Set S} {G : Set (Space 3)}
    {g : Fin 3 → Smooth S} {w : StressFamily S (Fin 3) J}
    (h : NormalizedFamily G K 2 g w) (N : ℝ) (l : J) :
    ∃ φ H : Smooth S, Supported K φ ∧ Supported K H ∧
      (∀ (i : Fin 3) (z : S), (w.P N l i).val z =
        partialX i φ.val z + if i = 2 then H.val z else 0) ∧
      (∀ z : S, ∑ i : Fin 3, partialX i (partialX i φ.val) z = -partialX 2 H.val z) ∧
      (∀ t : ℝ, ∀ y ∈ frontier G, ∀ n : Space 3, fderiv ℝ φ.val (t,y) (0,n) = 0) ∧
      (∀ t : ℝ, (∫ y in G, φ.val (t,y)) = 0) := by
  obtain ⟨hφ,hH,he,hp,hb,hm⟩ := h.vertical N l
  refine ⟨_,_,hφ,hH,?_,?_,hb,hm⟩
  · intro i z
    have hg := congrArg (ev z) (he i)
    simp only [map_add (ev z), apply_ite (ev z),map_zero (ev z)] at hg
    exact hg
  · intro z
    have hg := congrArg (ev z) hp
    simp only [map_sum (ev z),map_neg (ev z)] at hg
    exact hg
#print axioms raw_vertical

theorem raw_error {K : Set S} {G : Set (Space 3)}
    {g : Fin 3 → Smooth S} {w : StressFamily S (Fin 3) J}
    (h : NormalizedFamily G K 2 g w) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℝ, 1 ≤ N → ∀ i, ∀ n ≤ k, ∀ z : S,
      ∀ v : Fin n → S, (∀ j, ‖v j‖ ≤ 1) →
      ‖iteratedFDeriv ℝ n (w.err N i).val z v‖ ≤ (N⁻¹) ^ 2 * A := by
  obtain ⟨A,hA,he⟩ := h.estimate k
  refine ⟨A,hA,fun N hN i n hn z v hv => ?_⟩
  have hb := (iteratedFDeriv ℝ n (w.err N i).val z).le_opNorm v
  exact (hb.trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun j _ => norm_nonneg (v j)) (fun j _ => hv j)))).trans
      (he N hN i n hn z)
#print axioms raw_error
```
