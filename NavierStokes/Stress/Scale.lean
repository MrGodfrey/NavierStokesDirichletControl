module

public import NavierStokes.Stress.Assembly
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring.Basic

/-!
# Restoring the scale after the normalized compact stress construction

At lines 3571–3589 put q = r/δ and first construct the frame for the
normalized force. The physical amplitudes are multiplied by s with s²=q.
The entire shift, including the cutoff square, consequently scales by q.
All factors below are constant in space and time.
-/

@[expose] public section

namespace NavierStokes.Stress

variable {I L A : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  [CommRing A] [Algebra ℝ A]

theorem scaled_amplitude_sum [DecidableEq L] (m : L → ℝ) (χ s q : ℝ) (hs : s ^ 2 = q)
    (l : L) :
    ∑ k, (s * amplitude m χ k l) ^ 2 = q * shift m χ + q * χ * m l := by
  simp only [mul_pow, hs, ← Finset.mul_sum, amplitude_sum]
  ring1

/-- The precise leading identity used by the differential-algebra calculation.
It works both pointwise over the reals and in the smooth function algebra. -/
theorem scale_leading (v : I) (κ s q : ℝ) (hs : s ^ 2 = q)
    (M : I → I → A) (ρ : A) (α : L → A) (ξ : L → I → A)
    (leading : ∀ i j, ∑ l, (α l * principal v (ξ l) i) * (α l * principal v (ξ l) j) =
      M i j + if i = j then κ • ρ else 0) (i j : I) :
    ∑ l, ((s • α l) * principal v (ξ l) i) * ((s • α l) * principal v (ξ l) j) =
      q • M i j + if i = j then κ • (q • ρ) else 0 := by
  have sq : s * s = q := by rwa [← pow_two]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sq, ← Finset.smul_sum, leading]
  rw [smul_add]
  split
  · rw [smul_comm q κ, smul_smul κ q]
  · rw [smul_zero]

theorem sqrt_leading (v : I) (κ q : ℝ) (hq : 0 ≤ q)
    (M : I → I → A) (ρ : A) (α : L → A) (ξ : L → I → A)
    (leading : ∀ i j, ∑ l, (α l * principal v (ξ l) i) * (α l * principal v (ξ l) j) =
      M i j + if i = j then κ • ρ else 0) (i j : I) :
    ∑ l, ((Real.sqrt q • α l) * principal v (ξ l) i) *
      ((Real.sqrt q • α l) * principal v (ξ l) j) =
      q • M i j + if i = j then κ • (q • ρ) else 0 :=
  scale_leading v κ _ q (Real.sq_sqrt hq) M ρ α ξ leading i j

variable (d : I → A →ₗ[ℝ] A) (v : I)

theorem potential_scale (s : ℝ) (ψ : A) (i : I) :
    potential d v (s • ψ) i = s • potential d v ψ i := by
  simp only [potential, map_smul, ← Finset.smul_sum, smul_add]
  split <;> simp

omit [Fintype L] in
theorem transport_scale (s : ℝ) (ξ : I → A) (α : A) (i : I) :
    transport d v ξ (s • α) i = s • transport d v ξ α i := by
  unfold transport
  simp only [map_smul, smul_mul_assoc, ← Finset.smul_sum, ← smul_add, ← smul_neg]
  split <;> simp [smul_add]

omit [Fintype L] in
theorem waves_scale (s : ℝ) (t : A) (α c z : L → A) (p : L ⊕ L) (i : I) :
    waves d v t (fun l => s • α l) c z p i = s • waves d v t α c z p i := by
  cases p <;> simp [waves, potential_scale]

theorem secondOrder_scale (s q : ℝ) (hs : s ^ 2 = q)
    (α : L → A) (ξ : L → I → A) (i j : I) :
    secondOrder d v (fun l => s • α l) ξ i j = q • secondOrder d v α ξ i j := by
  have sq : s * s = q := by rwa [← pow_two]
  simp only [secondOrder, potential_scale, transport_scale, smul_mul_assoc, mul_smul_comm,
    smul_smul, sq, ← smul_add, ← Finset.smul_sum]

theorem fourthOrder_scale (s q : ℝ) (hs : s ^ 2 = q) (α : L → A) (i j : I) :
    fourthOrder d v (fun l => s • α l) i j = q • fourthOrder d v α i j := by
  have sq : s * s = q := by rwa [← pow_two]
  simp only [fourthOrder, potential_scale, smul_mul_assoc, mul_smul_comm, smul_smul, sq,
    ← Finset.smul_sum]

omit [DecidableEq I] in
theorem meanForce_scale (s q : ℝ) (hs : s ^ 2 = q) (P : I → A) (i : I) :
    meanForce d (fun j => s • P j) i = q • meanForce d P i := by
  have sq : s * s = q := by rwa [← pow_two]
  simp only [meanForce, pow_two, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, sq,
    ← Finset.smul_sum]
  rw [smul_sub, smul_smul q, smul_smul q, mul_comm q, mul_comm q]

end NavierStokes.Stress
