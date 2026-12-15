module

public import NavierStokes.Energy.PhysicalInitial
public import NavierStokes.Energy.NonlinearTesting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Passing from stage identities to a distributional test identity

The two linear terms are ordinary L² pairings. Both nonlinear and
forcing terms are L¹ dual pairings with varying bounded tests.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Energy

variable {α X ι : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] {l : Filter ι}

theorem lpNorm_one_tendsto_of_two [IsFiniteMeasure μ] {f : ι → α → X}
    (hf : ∀ i, MemLp (f i) 2 μ) (ht : Tendsto (fun i => lpNorm (f i) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => lpNorm (f i) 1 μ) l (𝓝 0) := by
  have hc : MemLp (fun _ : α => (1 : ℝ)) 2 μ := memLp_const _
  have h (i : ι) : lpNorm (f i) 1 μ ≤ lpNorm (f i) 2 μ * lpNorm (fun _ => (1 : ℝ)) 2 μ := by
    have he := (lpNorm_of_pointwise_product (hf i) hc (hf i).aestronglyMeasurable
      (a := 1) (b := 1) zero_lt_one zero_lt_one zero_le_one (p := 2) (q := 2) (r := 1)
      zero_lt_one (by norm_num) (by norm_num) (by simp)).2
    simpa only [Real.rpow_one, one_mul] using he
  refine squeeze_zero (fun _ => lpNorm_nonneg) h ?_
  simpa only [zero_mul] using ht.mul (tendsto_const_nhds (x := lpNorm (fun _ => (1 : ℝ)) 2 μ))

theorem path_inner_integrable [InnerProductSpace ℝ X]
    {u v : α → X} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun t => ⟪u t, v t⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp _) (hv.toLp _)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with t ht ht'
  rw [ht, ht']

theorem test_limit_algebra [l.NeBot] {A B C D : ι → α → ℝ} {a b c d : α → ℝ}
    (hA : ∀ i, Integrable (A i) μ) (hB : ∀ i, Integrable (B i) μ)
    (hC : ∀ i, Integrable (C i) μ) (hD : ∀ i, Integrable (D i) μ)
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ)
    (ta : Tendsto (fun i => ∫ t, A i t ∂μ) l (𝓝 (∫ t, a t ∂μ)))
    (tb : Tendsto (fun i => ∫ t, B i t ∂μ) l (𝓝 (∫ t, b t ∂μ)))
    (tc : Tendsto (fun i => ∫ t, C i t ∂μ) l (𝓝 (∫ t, c t ∂μ)))
    (td : Tendsto (fun i => ∫ t, D i t ∂μ) l (𝓝 (∫ t, d t ∂μ)))
    (he : ∀ i, (∫ t, A i t + (-1 * B i t - C i t + D i t) ∂μ) = 0) :
    (∫ t, -a t + b t + c t - d t ∂μ) = 0 := by
  erw [integral_sub ((ha.neg.add hb).add hc) hd, integral_add (ha.neg.add hb) hc,
    integral_add ha.neg hb, integral_neg]
  apply tendsto_nhds_unique (((ta.neg.add tb).add tc).sub td)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  have hi := he i
  simp only [neg_one_mul] at hi
  erw [integral_add (hA i) (((hB i).neg.sub (hC i)).add (hD i)),
    integral_add ((hB i).neg.sub (hC i)) (hD i), integral_sub (hB i).neg (hC i),
    integral_neg] at hi
  linarith only [hi]

variable [InnerProductSpace ℝ X] [CompleteSpace X]
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem projected_test_limit [l.NeBot] [l.IsCountablyGenerated]
    (M : X →L[ℝ] H) (K : X →L[ℝ] G)
    {y : ι → α → X} {u φ ψ : α → X} (hy : WeakL2 μ l y u)
    (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ)
    {F C : ι → α → StrongDual ℝ X} {f c : α → StrongDual ℝ X}
    (hF : ∀ i, MemLp (F i) 1 μ) (hf : MemLp f 1 μ)
    (tF : Tendsto (fun i => lpNorm (fun t => F i t - f t) 1 μ) l (𝓝 0))
    (hC : ∀ i, MemLp (C i) 1 μ) (hc : MemLp c 1 μ)
    (tC : Tendsto (fun i => lpNorm (fun t => C i t - c t) 1 μ) l (𝓝 0))
    {w : ι → α → X} (hw : ∀ i, AEStronglyMeasurable (w i) μ)
    {R : ℝ} (hwR : ∀ i, ∀ᵐ t ∂μ, ‖w i t‖ ≤ R) (hR : ∀ᵐ t ∂μ, ‖φ t‖ ≤ R)
    (tw : ∀ᵐ t ∂μ, Tendsto (fun i => w i t) l (𝓝 (φ t)))
    (he : ∀ i, (∫ t, ⟪M (ψ t), M (y i t)⟫ +
      (-1 * ⟪K (φ t), K (y i t)⟫ - C i t (w i t) + F i t (w i t)) ∂μ) = 0) :
    (∫ t, -⟪M (ψ t), M (u t)⟫ + ⟪K (φ t), K (u t)⟫ +
      c t (φ t) - f t (φ t) ∂μ) = 0 := by
  have hm := hψ.continuousLinearMap_comp M
  have hk := hφ.continuousLinearMap_comp K
  exact test_limit_algebra
    (fun i => path_inner_integrable hm ((hy.map M).mem i))
    (fun i => path_inner_integrable hk ((hy.map K).mem i))
    (fun i => pairing_integrable (hC i) (hw i) (hwR i))
    (fun i => pairing_integrable (hF i) (hw i) (hwR i))
    (path_inner_integrable hm (hy.map M).limit)
    (path_inner_integrable hk (hy.map K).limit)
    (pairing_integrable hc hφ.aestronglyMeasurable hR)
    (pairing_integrable hf hφ.aestronglyMeasurable hR)
    ((hy.map M).test _ hm) ((hy.map K).test _ hk)
    (pairing_tendsto hC hc tC hw hwR tw) (pairing_tendsto hF hf tF hw hwR tw) he

end NavierStokes.Energy
