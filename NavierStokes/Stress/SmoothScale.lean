module

public import NavierStokes.Stress.SmoothWaveBounds
public import NavierStokes.Stress.Scale

/-!
# Restoring physical size in a smooth compact stress family

The normalized data determine the family once and for all. Scaling by
q ≥ 0 multiplies its waves and potentials by √q, and its pressure, force
and remainder by q. The same constants apply simultaneously for all q
after extracting this factor from the remainder estimate.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open scoped ContDiff
open Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type*} {K : Set E}

theorem Smooth.Supported.smul {f : Smooth E} (hf : Supported K f) (r : ℝ) :
    Supported K (r • f) :=
  (tsupport_smul_subset_right (fun _ => r) f.val).trans hf

namespace StressFamily

def scaled (w : StressFamily E I J) (q : ℝ) : StressFamily E I J where
  ψ N l := Real.sqrt q • w.ψ N l
  P N l i := Real.sqrt q • w.P N l i
  p N := q • w.p N
  F := q • w.F
  err N i := q • w.err N i

variable {w : StressFamily E I J}

theorem ErrorBound.scaled {k : ℕ} {A : ℝ} (h : w.ErrorBound k A)
    (q : ℝ) (hq : 0 ≤ q) : (w.scaled q).ErrorBound k (q * A) := by
  intro N hN i n hn x
  have hd : ContDiffAt ℝ n (w.err N i).val x :=
    ((regular (w.err N i)).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt
  change ‖iteratedFDeriv ℝ n (q • (w.err N i).val) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_of_nonneg hq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h N hN i n hn x) hq

variable [Fintype I] [DecidableEq I] [Fintype J]
variable {a : Axes E I} {v : I} {g : I → Smooth E}

theorem Valid.scaled (h : w.Valid a v K g) (q : ℝ) (hq : 0 ≤ q) :
    (w.scaled q).Valid a v K (q • g) := by
  refine ⟨h.hF.smul q, fun N l => (h.hψ N l).smul _, ?_,
    fun N l i => (h.hP N l i).smul _, ?_, fun N => (h.hp N).smul _,
    fun N i => (h.herr N i).smul _, ?_, ?_, ?_⟩
  · intro N l
    funext i
    simp only [StressFamily.scaled, potential_scale, h.eqP]
  · intro N l
    simp only [StressFamily.scaled, map_smul, ← Finset.smul_sum, h.divP, smul_zero]
  · intro N hN i
    simp only [StressFamily.scaled, Pi.smul_apply, map_smul,
      meanForce_scale a.d _ _ (Real.sq_sqrt hq), ← Finset.smul_sum,
      ← smul_add, h.balance N hN i]
    rw [smul_add]
    split <;> simp
  · intro k
    obtain ⟨A, hA, bd⟩ := h.estimate k
    exact ⟨q * A, mul_nonneg hq hA, bd.scaled q hq⟩
  · intro l
    obtain ⟨ξ, r, α, hα, e⟩ := h.mode l
    refine ⟨ξ, r, Real.sqrt q • α, hα.smul _, fun N => ?_⟩
    simp only [StressFamily.scaled, e, mul_smul_comm, smul_mul_assoc]

/-- The bounds in this conclusion quantify over q after the choice of A. -/
theorem Valid.uniform_scaled (h : w.Valid a v K g) :
    (∀ q : ℝ, 0 ≤ q → (w.scaled q).Valid a v K (q • g)) ∧
    ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ q : ℝ, 0 ≤ q → (w.scaled q).ErrorBound k (q * A) := by
  refine ⟨h.scaled, fun k => ?_⟩
  obtain ⟨A, hA, bd⟩ := h.estimate k
  exact ⟨A, hA, bd.scaled⟩

/-- For a fixed normalized family the constant is uniform both in the
physical scale and in the spatial frequency. The two terms are the wave
component and the scalar vertical input, with the same mixed derivatives. -/
theorem Valid.uniform_scaled_mode (h : w.Valid a v K g) (hK : IsCompact K)
    (τ : E) (ht : ∀ i, a.coord i τ = 0) (l : J) (i : I) (js : List (Option I)) :
    let Djs := mixed (a.spacetimeD τ) js
    let H := verticalInput (a.spacetimeD τ) some
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 ≤ q → ∀ N : ℝ, 1 ≤ N → ∀ x,
      |ev x (Djs ((w.scaled q).P N l i))| + |ev x (Djs (H ((w.scaled q).ψ N l)))| ≤
        Real.sqrt q * C * N ^ order spatialWeight js := by
  obtain ⟨⟨A, hA, bA⟩, ⟨B, hB, bB⟩⟩ := h.mode_growth hK τ ht l i js
  refine ⟨A + B, add_nonneg hA hB, fun q _ N hn x => ?_⟩
  have H (r : ℝ) (f : Smooth E) :
      verticalInput (a.spacetimeD τ) some (r • f) =
        r • verticalInput (a.spacetimeD τ) some f := by
    simp only [verticalInput, map_smul, Finset.smul_sum]
  simp only [StressFamily.scaled, H, map_smul, smul_eq_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg q)]
  rw [← mul_add, mul_assoc, add_mul A]
  exact mul_le_mul_of_nonneg_left (add_le_add (bA N hn x) (bB N hn x)) (Real.sqrt_nonneg q)

end StressFamily
end
end NavierStokes.Stress
