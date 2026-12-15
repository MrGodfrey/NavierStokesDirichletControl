module

public import NavierStokes.Energy.NormalInterpolation
public import NavierStokes.Energy.MixedGraph
public import NavierStokes.Spaces.GeneralRellichFour

/-!
# Strong L² in time and L⁴ in space for mixed-boundary paths
-/

@[expose] public section

open Set Filter MeasureTheory Topology

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (Γ : Set (Point d)) (hd : d = 2 ∨ d = 3)
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

set_option synthInstance.maxSize 1024 in
/-- A uniform estimate on the entire graph path gives spatial L⁴
convergence on the same subsequence as mass convergence. -/
theorem normal_path_four_tendsto {ι : Type*} {l : Filter ι}
    {u : ι → α → D.NormalGraph Γ} {v : α → D.NormalGraph Γ}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    {C : ℝ} (hC : ∀ n, lpNorm (u n) 2 μ ≤ C)
    (ht : Tendsto (fun n => lpNorm
      (fun t => D.normalEmbed Γ (u n t) - D.normalEmbed Γ (v t)) 2 μ) l (𝓝 0)) :
    Tendsto (fun n => lpNorm
      (fun t => D.normalEmbedFour Γ hd (u n t) - D.normalEmbedFour Γ hd (v t)) 2 μ)
      l (𝓝 0) := by
  exact @Energy.quarter_path_tendsto (D.NormalGraph Γ) D.Velocity D.VelocityFour
    (D.NormalGraph Γ).normedAddCommGroup (D.normalGraphInnerProduct Γ).toNormedSpace
    _ _ _ _ (D.normalEmbed Γ) (D.normalEmbedFour Γ hd) _ α _ μ
    (D.sobolevSixConst_nonneg hd) (D.normalEmbedFour_interpolation Γ hd)
    ι l u v hu hv C hC ht

end NavierStokes.Domain
