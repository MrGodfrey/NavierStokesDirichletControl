module

public import NavierStokes.Spaces.HighWall

/-!
# Tangential jets depend only on the trace

A chart with identity differential at the centre realizes each tangent
vector as the derivative of a curve in the boundary.
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x v : Point d} {f g : Point d → ℝ}

theorem wall_curve (hx : x ∈ frontier D.carrier) (hv : ⟪D.normal x,v⟫ = 0) :
    ∃ γ : ℝ → Point d, γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 0, γ t ∈ frontier D.carrier := by
  obtain ⟨C⟩ := flatChart_exists hx
  let w := fun t : ℝ => t • v
  have hw : HasDerivAt w v 0 := by simpa [w] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have h0 : w 0 = C.e x := by simp [w,C.origin]
  have he := C.inverse_deriv
  rw [← h0] at he
  refine ⟨C.e.symm ∘ w, by rw [Function.comp_apply,h0,C.e.left_inv C.center],
    he.comp_hasDerivAt _ hw,?_⟩
  have ht : w 0 ∈ C.e.target := h0.symm ▸ C.e.map_source C.center
  filter_upwards [hw.continuousAt (C.e.open_target.mem_nhds ht)] with t h
  have ht' : w t ∈ C.e.target := h
  rw [Function.comp_apply,C.wall _ (C.e.map_target ht'), C.e.right_inv ht']
  simp [w,real_inner_smul_right,hv]

theorem wallDiff_congr (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (hg : ContDiffOn ℝ ∞ g (closure D.carrier)) (he : EqOn f g (frontier D.carrier))
    (i : Fin d) : EqOn (D.wallDiff i f) (D.wallDiff i g) (frontier D.carrier) := by
  intro x hx
  obtain ⟨γ,h0,hd,ht⟩ := wall_curve hx (D.wallAxis_tangent i hx)
  have hh {u : Point d → ℝ} (hu : ContDiffOn ℝ ∞ u (closure D.carrier)) :
      HasDerivAt (u ∘ γ) (D.wallDiff i u x) 0 := by
    have H := (hu.differentiableOn (by simp) x (frontier_subset_closure hx)).hasFDerivWithinAt
    rw [← h0] at H
    have hm := H.comp_hasDerivAt (0:ℝ) hd (ht.mono fun _ h => frontier_subset_closure h)
    rw [h0] at hm
    exact hm
  exact (hh hf).unique ((hh hg).congr_of_eventuallyEq (ht.mono fun _ h => he h))

theorem wallWord_trace_congr (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (hg : ContDiffOn ℝ ∞ g (closure D.carrier)) (he : EqOn f g (frontier D.carrier))
    (l : List (Fin d)) :
    EqOn (D.wallWord l f) (D.wallWord l g) (frontier D.carrier) := by
  induction l generalizing f g with
  | nil => exact he
  | cons i l ih =>
    exact ih (wallDiff_smooth hf i) (wallDiff_smooth hg i) (wallDiff_congr hf hg he i)

theorem wallJets_congr (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (hg : ContDiffOn ℝ ∞ g (closure D.carrier)) (he : EqOn f g (frontier D.carrier))
    (k : ℕ) : D.wallJets k f = D.wallJets k g := by
  ext l x
  rw [wallJets_apply hf,wallJets_apply hg]
  exact wallWord_trace_congr hf hg he l.val x.property

theorem wallJets_zero (D : Domain d) (k : ℕ) : D.wallJets k 0 = 0 := by
  have h := wallJets_smul (D := D) (f := 0) contDiffOn_const (0:ℝ) k
  simpa using h

theorem wallJets_eq_zero (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (he : EqOn f 0 (frontier D.carrier)) (k : ℕ) : D.wallJets k f = 0 :=
  (wallJets_congr hf contDiffOn_const he k).trans (D.wallJets_zero k)

end NavierStokes.Domain
