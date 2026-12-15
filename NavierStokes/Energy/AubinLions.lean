module

public import NavierStokes.Energy.PairingStrong
public import NavierStokes.Energy.WeakDissipation

/-!
# Joint compactness in the energy and mass spaces
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {i : V →L[ℝ] H} {a b C M : ℝ} {v : ℕ → ℝ → V} {y : H}

/-- Strong mass convergence, weak energy convergence and weak convergence
uniformly in time for each fixed mass test, on a single subsequence. -/
theorem aubin_lions (hi : IsCompact (closure (i '' Metric.closedBall (0 : V) 1)))
    (h : PairingEquicontinuous i (fun n t => i (v n t)) a b)
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hb : ∀ n, lpNorm (v n) 2 (timeMeasure a b) ≤ C)
    (hM : 0 ≤ M) (hm : ∀ n t, t ∈ Icc a b → ‖i (v n t)‖ ≤ M)
    (hc : ∀ n, ContinuousOn (v n) (Icc a b)) (hab : a ≤ b)
    (hstart : Tendsto (fun n => i (v n a)) atTop (𝓝 y)) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → H) (g : ℝ → V),
      StrictMono φ ∧ u a = y ∧ (∀ z, ContinuousOn (fun t => ⟪u t, z⟫) (Icc a b)) ∧
      MemLp u 2 (timeMeasure a b) ∧
      Tendsto (fun n => lpNorm (fun t => i (v (φ n) t) - u t) 2 (timeMeasure a b))
        atTop (𝓝 0) ∧
      (∀ z : H, TendstoUniformlyOn (fun n t => ⟪z, i (v (φ n) t)⟫)
        (fun t => ⟪z, u t⟫) atTop (Icc a b)) ∧
      WeakL2 (timeMeasure a b) atTop (v ∘ φ) g ∧
      (fun t => i (g t)) =ᵐ[timeMeasure a b] u := by
  obtain ⟨φ, u, hφ, hu, hs, hp⟩ := compact_pairings hi h hv hb hM hm
  obtain ⟨ψ, g, hψ, hg, he⟩ := weakL2_subseq_identify i (v ∘ φ) (fun n => hv (φ n))
    (fun n => hb (φ n)) hu hs
  refine ⟨φ ∘ ψ, u, g, hφ.comp hψ, ?_, ?_, hu, hs.comp hψ.tendsto_atTop, ?_, hg, he⟩
  · refine ext_inner_left ℝ fun z => tendsto_nhds_unique
      ((hp z).tendsto_at (left_mem_Icc.mpr hab)) ?_
    exact tendsto_const_nhds.inner (hstart.comp hφ.tendsto_atTop)
  · intro z
    simp only [real_inner_comm z]
    exact (hp z).continuousOn (Eventually.of_forall
      (fun n => continuousOn_const.inner (i.continuous.comp_continuousOn (hc (φ n))))).frequently
  · intro z
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      hψ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hp z) ε hε)

end NavierStokes.Energy.Galerkin
