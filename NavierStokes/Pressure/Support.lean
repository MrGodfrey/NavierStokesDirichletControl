module

public import NavierStokes.Pressure.LocalInverse
import Mathlib.Tactic.Linarith

/-!
# Support of the local divergence inverse

The time support is contained in the original time projection. A spatial
segment can extend a distance at most r from the original ball. Thus the
output lies in the closed ball of radius 2r, compactly inside the 3r ball.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory Metric TopologicalSpace
open scoped Distributions

variable {d : ℕ}

def cylinder (I : Opens ℝ) (c : Point d) (r : ℝ) : Opens (SpaceTime d) :=
  ⟨(I : Set ℝ) ×ˢ ball c r, I.isOpen.prod isOpen_ball⟩

def enclosing (c : Point d) (r : ℝ) (K : Compacts (SpaceTime d)) : Compacts (SpaceTime d) :=
  ⟨(Prod.fst '' (K : Set (SpaceTime d))) ×ˢ closedBall c (2*r),
    (K.isCompact.image continuous_fst).prod (isCompact_closedBall c (2*r))⟩

variable {I : Opens ℝ} {c : Point d} {r : ℝ} {K : Compacts (SpaceTime d)}

theorem enclosing_subset (hr : 0 < r) (hK : (K : Set (SpaceTime d)) ⊆ cylinder I c r) :
    (enclosing c r K : Set (SpaceTime d)) ⊆ cylinder I c (3*r) := by
  intro z hz
  obtain ⟨⟨x, hx, eq⟩, hdist⟩ := hz
  exact ⟨eq ▸ (hK hx).1, closedBall_subset_ball (by linarith : 2*r < 3*r) hdist⟩

theorem shifted_dist {p : Param d} (hp : p ∈ params c r) {z : SpaceTime d}
    (hz : (z - p.2 • ((0 : ℝ), p.1-c)).2 ∈ closedBall c r) :
    z.2 ∈ closedBall c (2*r) := by
  let u := p.2 • (p.1-c)
  have hu : ‖u‖ ≤ r := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg hp.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.2.2).trans
      (mem_closedBall_iff_norm.mp hp.1)
  have hz' : dist (z.2 - u) c ≤ r := hz
  have he : dist z.2 (z.2-u) = ‖u‖ := by rw [dist_eq_norm, sub_sub_cancel]
  rw [mem_closedBall, two_mul]
  exact (dist_triangle _ (z.2-u) _).trans (add_le_add (he.le.trans hu) hz')

theorem solve_support {ρ : Point d → ℝ} {f : SpaceTime d → ℝ}
    (hK : (K : Set (SpaceTime d)) ⊆ cylinder I c r)
    (hρ : ∀ y ∉ closedBall c r, ρ y = 0) (hf : EqOn f 0 (K : Set (SpaceTime d))ᶜ)
    (i : Fin d) : EqOn (solve c r ρ f i) 0 (enclosing c r K : Set (SpaceTime d))ᶜ := by
  intro z hz
  have ht (p : Param d) : (z - p.2 • ((0 : ℝ),p.1-c)).1 = z.1 := by simp
  have zero₁ (p : Param d) (hp : p ∈ params c r) : kernel c f (density ρ) i z p = 0 := by
    have h : f (z - p.2 • ((0 : ℝ),p.1-c)) = 0 := by
      apply hf
      intro h
      exact hz ⟨⟨_, h, ht p⟩, shifted_dist hp (ball_subset_closedBall (hK h).2)⟩
    simp only [kernel, term, h, zero_mul, mul_zero]
  have zero₂ (p : Param d) (hp : p ∈ params c r) : kernel c (density ρ) f i z p = 0 := by
    by_cases h : (z.1,p.1) ∈ K
    · have hh : ρ (z - p.2 • ((0 : ℝ),p.1-c)).2 = 0 := hρ _
        (fun hy => hz ⟨⟨_,h,rfl⟩, shifted_dist hp hy⟩)
      simp only [kernel, term, density, hh, zero_mul, mul_zero]
    · have h' : f (z.1,p.1) = 0 := hf h
      simp [kernel, term, h']
  have H (k : Param d → ℝ) (h : ∀ p ∈ params c r, k p = 0) :
      (∫ p in params c r, k p) = 0 := by
    rw [setIntegral_congr_fun (compact_params c r).measurableSet (g := fun _ => 0) h, integral_zero]
  change (∫ p in params c r, kernel c f (density ρ) i z p) -
    (∫ p in params c r, kernel c (density ρ) f i z p) = 0
  rw [H _ zero₁, H _ zero₂, sub_zero]

end
end NavierStokes.Pressure
