module

public import NavierStokes.Energy.MixedSkew
import Mathlib.Tactic.Linarith
public import NavierStokes.Energy.NonlinearLimit
public import NavierStokes.Pressure.LiftSkew
public import NavierStokes.Pressure.LiftWeak

/-!
# The zero-trace tests inside the graph with normal boundary values

The flux identity uses the zero trace of the test. Neither the advecting
velocity nor an arbitrary finite-dimensional projection has zero trace.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (Γ : Set (Point d)) (hd : d = 2 ∨ d = 3)

def toNormalGraph : D.VGraph →L[ℝ] D.NormalGraph Γ :=
  D.toH1Graph.codRestrict (D.NormalGraph Γ) fun z =>
    D.V_subset_VNormal Γ (D.VEmbed_mem z)

@[simp] theorem toNormalGraph_val (z : D.VGraph) :
    (D.toNormalGraph Γ z).val = D.toH1Graph z := rfl

theorem normalEmbed_toNormalGraph (z : D.VGraph) :
    D.normalEmbed Γ (D.toNormalGraph Γ z) = D.VEmbed z := rfl

theorem normalEmbedFour_toNormalGraph (z : D.VGraph) :
    D.normalEmbedFour Γ hd (D.toNormalGraph Γ z) = D.VEmbedFour hd z :=
  D.fourEmbed_toH1Graph hd z

def mixedFlux (u : D.NormalGraph Γ) : D.VDual :=
  D.fluxDual (D.normalEmbedFour Γ hd u) (D.normalEmbedFour Γ hd u)

theorem mixedFlux_apply (u : D.NormalGraph Γ) (z : D.VGraph) :
    D.mixedFlux Γ hd u z =
      D.mixedTrilinear (D.normalEmbedFour Γ hd u) u.val.val.snd (D.VEmbedFour hd z) := by
  rw [mixedFlux,D.fluxDual_apply]
  have he := D.mixedTrilinear_skew_full hd (D.normalEmbed_divFree Γ u)
    (D.normalEmbedFour_ae Γ hd u) z u.val
  exact neg_eq_iff_eq_neg.mpr he

theorem mixedFlux_fullRate (u : D.NormalGraph Γ) (z : D.VGraph) :
    Pressure.fullRate hd u.val z = ⟪z.val.snd,u.val.val.snd⟫ + D.mixedFlux Γ hd u z := by
  rw [Pressure.fullRate,D.mixedFlux_apply]
  rfl

theorem mixedSkew_toNormalGraph (u : D.NormalGraph Γ) (z : D.VGraph) :
    D.mixedSkew Γ hd u u (D.toNormalGraph Γ z) = D.mixedFlux Γ hd u z := by
  rw [D.mixedSkew_apply Γ hd,D.normalEmbedFour_toNormalGraph]
  change 1 / 2 * (D.mixedTrilinear (D.normalEmbedFour Γ hd u) u.val.val.snd
    (D.VEmbedFour hd z) - D.mixedTrilinear (D.normalEmbedFour Γ hd u)
    z.val.snd (D.normalEmbedFour Γ hd u)) = _
  rw [← D.mixedFlux_apply,mixedFlux,D.fluxDual_apply]
  linarith

variable {μ : Measure ℝ}

private theorem path_bound_of_convergence {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → ℝ → E} {v : ℝ → E} (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (ht : Tendsto (fun n => lpNorm (u n - v) 2 μ) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ n, lpNorm (u n) 2 μ ≤ C := by
  obtain ⟨R,hR⟩ := ht.bddAbove_range
  refine ⟨R + lpNorm v 2 μ,fun n => ?_⟩
  have h := lpNorm_add_le (g := v) ((hu n).sub hv) (by norm_num)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add_left (hR (mem_range_self n)) _)

theorem normalTest_four_mem {u : ℝ → D.NormalGraph Γ} (hu : MemLp u 2 μ) :
    MemLp (fun t => D.normalEmbedFour Γ hd (u t)) 2 μ :=
  @MemLp.continuousLinearMap_comp ℝ ℝ (D.NormalGraph Γ) D.VelocityFour _ 2 μ
    (D.NormalGraph Γ).normedAddCommGroup _ _ (D.normalGraphInnerProduct Γ).toNormedSpace
    _ u hu (D.normalEmbedFour Γ hd)

theorem mixedFlux_path_mem {u : ℝ → D.NormalGraph Γ} (hu : MemLp u 2 μ) :
    MemLp (fun t => D.mixedFlux Γ hd (u t)) 1 μ := by
  have h := D.normalTest_four_mem Γ hd hu
  exact (D.fluxDual_path_le h h).1

theorem mixedFlux_path_tendsto {u : ℕ → ℝ → D.NormalGraph Γ} {v : ℝ → D.NormalGraph Γ}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (ht : Tendsto (fun n => lpNorm
      (fun t => D.normalEmbedFour Γ hd (u n t) - D.normalEmbedFour Γ hd (v t)) 2 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (fun t => D.mixedFlux Γ hd (u n t) -
      D.mixedFlux Γ hd (v t)) 1 μ) atTop (𝓝 0) := by
  have h₁ := fun n => D.normalTest_four_mem Γ hd (hu n)
  have h₂ := D.normalTest_four_mem Γ hd hv
  obtain ⟨_,h⟩ := path_bound_of_convergence h₁ h₂ ht
  exact D.fluxDual_path_tendsto h₁ h₂ h ht

end NavierStokes.Domain
