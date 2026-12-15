module

public import NavierStokes.Layers.InnerDrives

/-! # Prescribed-time approximation by a smooth vector force

The statement includes all form data and uses the same equation,
pressure and weak continuity as the final scalar problem. -/

@[expose] public section

open Set
open scoped ContDiff
noncomputable section

namespace NavierStokes.Domain

open Strong

variable {d : ℕ} (D : Domain d)

theorem vector_steering (hd : d = 2 ∨ d = 3) {Q : Set (Point d)}
    (hQ : D.IsInteriorControl Q) {a b η : ℝ} (hab : a < b) (hη : 0 < η)
    {x y : D.Velocity} (hx : x ∈ D.V) (hy : y ∈ D.V) :
    ∃ (F : NavierStokes.Force d) (w : ℝ → D.VGraph), ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      tsupport F ⊆ Ioo a b ×ˢ Q ∧ ContinuousOn w (Icc a b) ∧
      D.LerayHopf x F (D.VEmbed ∘ w) a b ∧ D.SmallH1 (D.VEmbed (w b)-y) η := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨X,rfl⟩ := (D.range_VEmbed.symm ▸ hx : x ∈ range D.VEmbed)
  obtain ⟨Y,rfl⟩ := (D.range_VEmbed.symm ▸ hy : y ∈ range D.VEmbed)
  obtain ⟨N,hn,hr,ha⟩ := (stokesH2 D).physical_exists hd
  obtain ⟨τ,hτ,hb⟩ := exists_between hab
  obtain ⟨A,hA⟩ := (D.layerDrives hd N hn hr ha _ hQ).vector_arc hn X Y hτ hb hη
  refine ⟨A.F,A.w,A.smooth,A.compact,A.support.trans
    (prod_mono (Ioo_subset_Ioo A.early.1.le le_rfl) Subset.rfl),
    A.solution.continuous,A.leray hr,?_⟩
  rw [← map_sub,D.smallH1_iff_VNorm (D.VEmbed_mem _),D.VNorm_embed]
  exact hA

end NavierStokes.Domain
