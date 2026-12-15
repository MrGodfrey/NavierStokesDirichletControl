module

public import NavierStokes.Pressure.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The local operator on a fixed compact support

For each component, the order-k seminorm of the output is bounded
by a constant times the maximum of the input seminorms through k.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory Metric TopologicalSpace
open scoped ContDiff Distributions

variable {d : ℕ} (c : Point d) (r : ℝ)
  {ρ : Point d → ℝ} {f g : SpaceTime d → ℝ}

theorem kernel_int (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) (z : SpaceTime d) :
    IntegrableOn (kernel c f g i z) (params c r) :=
  ((kernel_smooth c hf hg i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    |>.integrableOn_compact (compact_params c r)

theorem solve_add (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) (z : SpaceTime d) :
    solve c r ρ (f + g) i z = solve c r ρ f i z + solve c r ρ g i z := by
  have hd := density_smooth hρ
  have h₁ : kernel c (f+g) (density ρ) i z =
      kernel c f (density ρ) i z + kernel c g (density ρ) i z := by
    funext p
    simp [kernel, term, add_mul, mul_add]
  have h₂ : kernel c (density ρ) (f+g) i z =
      kernel c (density ρ) f i z + kernel c (density ρ) g i z := by
    funext p
    simp [kernel, term, mul_add]
  simp only [solve, Pi.sub_apply, segment, h₁, h₂, Pi.add_apply]
  rw [integral_add (kernel_int c r hf hd i z) (kernel_int c r hg hd i z),
    integral_add (kernel_int c r hd hf i z) (kernel_int c r hd hg i z)]
  ring

theorem solve_smul (ρ : Point d → ℝ) (a : ℝ) (f : SpaceTime d → ℝ) (i : Fin d)
    (z : SpaceTime d) : solve c r ρ (a • f) i z = a • solve c r ρ f i z := by
  have h₁ : kernel c (a • f) (density ρ) i z = a • kernel c f (density ρ) i z := by
    funext p
    simp only [kernel, term, Pi.smul_apply, smul_eq_mul]
    ring
  have h₂ : kernel c (density ρ) (a • f) i z = a • kernel c (density ρ) f i z := by
    funext p
    simp only [kernel, term, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [solve, Pi.sub_apply, segment, h₁, h₂, Pi.smul_apply, integral_smul, smul_sub]

def openBall (c : Point d) (r : ℝ) : Opens (Point d) := ⟨ball c r, isOpen_ball⟩

variable {c r} {K : Compacts (SpaceTime d)} {I : Opens ℝ}

theorem density_off (ρ : 𝓓(openBall c r, ℝ)) : ∀ y ∉ closedBall c r, ρ y = 0 :=
  fun _ hy => ρ.zero_on_compl fun h => hy (ball_subset_closedBall h)

/-- Continuous operator on a fixed compact support. -/
def solveCompact (hr : 0 < r) (ρ : 𝓓(openBall c r, ℝ)) (i : Fin d)
    (hK : (K : Set (SpaceTime d)) ⊆ cylinder I c r) :
    𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] 𝓓_{enclosing c r K}(SpaceTime d, ℝ) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun f => solve c r ρ f i)
    (fun f g => solve_add c r ρ.contDiff f.contDiff g.contDiff i)
    (fun a f => solve_smul c r ρ a f i)
    (fun f => solve_smooth c r ρ.contDiff f.contDiff i)
    (fun f => solve_support hK (density_off ρ) f.zero_on_compl i)
    (by
      intro k _
      obtain ⟨B, hB, hb⟩ := ρ.hasCompactSupport.exists_bound_iteratedFDeriv ρ.contDiff k
      refine ⟨Finset.Iic k, 2 * r * 2^k * B * volume.real (params c r), by positivity, ?_⟩
      intro f z _
      apply solve_bound (by positivity) hB f.contDiff ρ.contDiff _ hb i z
      intro j hj x
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr hj)))

theorem solveCompact_apply (hr : 0 < r) (ρ : 𝓓(openBall c r, ℝ)) (i : Fin d)
    (hK : (K : Set (SpaceTime d)) ⊆ cylinder I c r)
    (f : 𝓓_{K}(SpaceTime d, ℝ)) :
    ⇑(solveCompact hr ρ i hK f) = solve c r ρ f i := rfl

end
end NavierStokes.Pressure
