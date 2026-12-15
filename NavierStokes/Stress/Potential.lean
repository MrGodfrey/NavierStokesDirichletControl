module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module

/-!
# Differential algebra of the compact potentials

The phase is represented by its real and imaginary parts. These identities
are valid in any commutative algebra of scalar fields with the indicated
derivative rules. All differentiations here are spatial.
-/

@[expose] public section

namespace NavierStokes.Stress

variable {A : Type*} [CommRing A] [Module ℝ A]
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (d : I → A →ₗ[ℝ] A) (v : I)

/-- Compact-potential operator from eq:compactpotential, with vertical index v. -/
def potential (ψ : A) (i : I) : A :=
  d i (-d v ψ) + if i = v then ∑ j, d j (d j ψ) else 0

theorem potential_solenoidal (comm : ∀ i j a, d i (d j a) = d j (d i a)) (ψ : A) :
    ∑ j, d j (potential d v ψ j) = 0 := by
  simp only [potential, map_add, Finset.sum_add_distrib, map_neg, Finset.sum_neg_distrib]
  simp only [apply_ite, map_zero, Fintype.sum_ite_eq', map_sum]
  have h (j : I) : d v (d j (d j ψ)) = d j (d j (d v ψ)) := by
    rw [comm v j, comm v j]
  simp only [h, neg_add_cancel]

omit [Fintype I] [DecidableEq I] in
/-- Ordered second derivative of the real potential, with t = 1/N.
The same formula for the imaginary part uses (s, -c) in place of (c, s). -/
theorem phase_derivative
    (leib : ∀ i a b, d i (a * b) = d i a * b + a * d i b)
    (t N c s α : A) (ξ : I → A)
    (inv : t * N = 1)
    (dt : ∀ i, d i t = 0) (dN : ∀ i, d i N = 0)
    (dξ : ∀ i j, d i (ξ j) = 0)
    (dc : ∀ i, d i c = -(N * ξ i * s)) (ds : ∀ i, d i s = N * ξ i * c)
    (i j : I) :
    d i (d j (t * t * α * c)) =
      c * (-(α * ξ i * ξ j) + t ^ 2 * d i (d j α)) +
        s * (t * (-(d i α * ξ j + d j α * ξ i))) := by
  simp only [leib, map_add, dt, dN, dξ, dc, ds, map_neg, zero_mul, mul_zero, add_zero, zero_add]
  calc
    _ = c * (-(α * ξ i * ξ j) * (t * N) ^ 2 + t ^ 2 * d i (d j α)) +
        s * (t * (-(d i α * ξ j + d j α * ξ i))) * (t * N) := by ring
    _ = _ := by rw [inv]; ring

/-- Symbol of the compact-potential operator. -/
def principal (ξ : I → A) (i : I) : A :=
  ξ i * ξ v - if i = v then ∑ j, ξ j ^ 2 else 0

def transport (ξ : I → A) (α : A) (i : I) : A :=
  -(d i α * ξ v + d v α * ξ i) + if i = v then 2 * ∑ j, d j α * ξ j else 0

theorem real_potential_expansion
    (leib : ∀ i a b, d i (a * b) = d i a * b + a * d i b)
    (t N c s α : A) (ξ : I → A)
    (inv : t * N = 1)
    (dt : ∀ i, d i t = 0) (dN : ∀ i, d i N = 0)
    (dξ : ∀ i j, d i (ξ j) = 0)
    (dc : ∀ i, d i c = -(N * ξ i * s)) (ds : ∀ i, d i s = N * ξ i * c)
    (i : I) :
    potential d v (t * t * α * c) i =
      c * (α * principal v ξ i + t ^ 2 * potential d v α i) - s * (t * transport d v ξ α i) := by
  have h := phase_derivative d leib t N c s α ξ inv dt dN dξ dc ds
  have trace : (∑ j, d j (d j (t * t * α * c))) =
      c * (-(α * ∑ j, ξ j ^ 2) + t ^ 2 * ∑ j, d j (d j α)) -
      s * (t * (2 * ∑ j, d j α * ξ j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h]
    ring
  unfold potential principal transport
  rw [trace, map_neg, h, map_neg]
  split <;> ring

theorem imaginary_potential_expansion
    (leib : ∀ i a b, d i (a * b) = d i a * b + a * d i b)
    (t N c s α : A) (ξ : I → A)
    (inv : t * N = 1)
    (dt : ∀ i, d i t = 0) (dN : ∀ i, d i N = 0)
    (dξ : ∀ i j, d i (ξ j) = 0)
    (dc : ∀ i, d i c = -(N * ξ i * s)) (ds : ∀ i, d i s = N * ξ i * c)
    (i : I) :
    potential d v (t * t * α * s) i =
      s * (α * principal v ξ i + t ^ 2 * potential d v α i) + c * (t * transport d v ξ α i) := by
  have hs (k) : d k s = -(N * ξ k * -c) := by rw [ds]; ring
  have hc (k) : d k (-c) = N * ξ k * s := by rw [map_neg, dc, neg_neg]
  rw [real_potential_expansion d v leib t N s (-c) α ξ inv dt dN dξ hs hc]
  ring

omit [Module ℝ A] in
/-- After multiplying (A + t² B) + i t L by a phase c+i s, the two
real tensor squares have no phase dependence and no odd powers of t. -/
theorem pair_expansion (c s t a b l a' b' l' : A) (circle : c ^ 2 + s ^ 2 = 1) :
    (c * (a + t ^ 2 * b) - s * (t * l)) * (c * (a' + t ^ 2 * b') - s * (t * l')) +
    (s * (a + t ^ 2 * b) + c * (t * l)) * (s * (a' + t ^ 2 * b') + c * (t * l')) =
      a * a' + t ^ 2 * (a * b' + b * a' + l * l') + t ^ 4 * (b * b') := by
  calc
    _ = (c ^ 2 + s ^ 2) *
        ((a + t ^ 2 * b) * (a' + t ^ 2 * b') + t ^ 2 * l * l') := by ring
    _ = _ := by rw [circle]; ring

/-- Exact remainder for a conjugate pair. Its coefficients are phase-free. -/
theorem potential_pair
    (leib : ∀ i a b, d i (a * b) = d i a * b + a * d i b)
    (t N c s α : A) (ξ : I → A)
    (inv : t * N = 1) (circle : c ^ 2 + s ^ 2 = 1)
    (dt : ∀ i, d i t = 0) (dN : ∀ i, d i N = 0)
    (dξ : ∀ i j, d i (ξ j) = 0)
    (dc : ∀ i, d i c = -(N * ξ i * s)) (ds : ∀ i, d i s = N * ξ i * c)
    (i j : I) :
    potential d v (t * t * α * c) i * potential d v (t * t * α * c) j +
    potential d v (t * t * α * s) i * potential d v (t * t * α * s) j =
      (α * principal v ξ i) * (α * principal v ξ j) +
      t ^ 2 * (α * principal v ξ i * potential d v α j +
        potential d v α i * (α * principal v ξ j) + transport d v ξ α i * transport d v ξ α j) +
      t ^ 4 * (potential d v α i * potential d v α j) := by
  simp only [real_potential_expansion d v leib t N c s α ξ inv dt dN dξ dc ds,
    imaginary_potential_expansion d v leib t N c s α ξ inv dt dN dξ dc ds]
  exact pair_expansion _ _ _ _ _ _ _ _ _ circle

/-- Mean convective force modulo a gradient, for real fields (eq:Dstress). -/
noncomputable def meanForce (P : I → A) (i : I) : A :=
  (1 / 2 : ℝ) • (∑ j, P j * d j (P i)) - (1 / 4 : ℝ) • d i (∑ j, P j ^ 2)

omit [DecidableEq I] in
theorem meanForce_div
    (leib : ∀ i a b, d i (a * b) = d i a * b + a * d i b)
    (P : I → A) (sol : ∑ j, d j (P j) = 0) (i : I) :
    meanForce d P i =
      (1 / 2 : ℝ) • (∑ j, d j (P i * P j)) - (1 / 4 : ℝ) • d i (∑ j, P j ^ 2) := by
  have h : ∑ j, d j (P i * P j) = ∑ j, P j * d j (P i) := by
    simp only [leib, Finset.sum_add_distrib, ← Finset.mul_sum, sol, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  rfl

variable {ι : Type*} [Fintype ι]

omit [DecidableEq I] in
theorem sum_meanForce
    (leib : ∀ i a b, d i (a * b) = d i a * b + a * d i b)
    (P : ι → I → A) (sol : ∀ l, ∑ j, d j (P l j) = 0) (i : I) :
    ∑ l, meanForce d (P l) i =
      (1 / 2 : ℝ) • (∑ j, d j (∑ l, P l i * P l j)) -
      (1 / 4 : ℝ) • d i (∑ l, ∑ j, P l j ^ 2) := by
  have times (r : ℝ) (v : ι → A) : (∑ l, r • v l) = r • ∑ l, v l := by
    let f : A →+ A := ⟨⟨fun x => r • x, smul_zero _⟩, smul_add r⟩
    exact (map_sum f v Finset.univ).symm
  simp only [fun l => meanForce_div d leib (P l) (sol l) i,
    Finset.sum_sub_distrib, times, map_sum]
  rw [Finset.sum_comm]

/-- Assemble the exact pressure and force balance (eq:stressvert). Here
ρ represents the scalar shift from Frame. Its coefficient is fixed by the integer frame in Waves or Planar.
The vertical component of the new force is independent of the wave fields. -/
theorem stress_balance
    (leib : ∀ i a b, d i (a * b) = d i a * b + a * d i b)
    (κ : ℝ) (g : I → A) (M R : I → I → A) (ρ : A)
    (P : ι → I → A) (sol : ∀ l, ∑ j, d j (P l j) = 0)
    (hor : ∀ i, i ≠ v → (∑ j, d j (M i j)) = (-2 : ℝ) • g i)
    (squares : ∀ i j, ∑ l, P l i * P l j =
      M i j + (if i = j then κ • ρ else 0) + R i j)
    (i : I) :
    g i + (∑ l, meanForce d (P l) i) +
      d i ((1 / 4 : ℝ) • (∑ l, ∑ j, P l j ^ 2) - (κ / 2) • ρ) =
    (if i = v then g v + (1 / 2 : ℝ) • (∑ j, d j (M v j)) else 0) +
      (1 / 2 : ℝ) • (∑ j, d j (R i j)) := by
  have diag : (∑ j, d j (if i = j then κ • ρ else 0)) =
      κ • d i ρ := by
    simp [apply_ite, map_smul]
  rw [sum_meanForce d leib P sol i]
  simp only [squares, map_add, Finset.sum_add_distrib, diag, map_sub, map_smul]
  split
  · subst i
    module
  · rename_i hi
    rw [hor i hi]
    module

/-- The connected construction uses both quadratures at every frequency. -/
def waves (t : A) (α c s : ι → A) : ι ⊕ ι → I → A :=
  Sum.elim (fun l => potential d v (t * t * α l * c l))
    (fun l => potential d v (t * t * α l * s l))

def secondOrder (α : ι → A) (ξ : ι → I → A) (i j : I) : A :=
  ∑ l, (α l * principal v (ξ l) i * potential d v (α l) j +
    potential d v (α l) i * (α l * principal v (ξ l) j) +
    transport d v (ξ l) (α l) i * transport d v (ξ l) (α l) j)

def fourthOrder (α : ι → A) (i j : I) : A :=
  ∑ l, potential d v (α l) i * potential d v (α l) j

/-- From phase differentiation and the *leading* frame identity to the
full force balance. Both coefficient tensors of the error are independent
of N, t = 1/N and the phases. -/
theorem wave_balance
    (leib : ∀ i a b, d i (a * b) = d i a * b + a * d i b)
    (comm : ∀ i j a, d i (d j a) = d j (d i a))
    (κ : ℝ) (g : I → A) (M : I → I → A) (ρ t N : A)
    (α c s : ι → A) (ξ : ι → I → A)
    (inv : t * N = 1) (circle : ∀ l, c l ^ 2 + s l ^ 2 = 1)
    (dt : ∀ i, d i t = 0) (dN : ∀ i, d i N = 0)
    (dξ : ∀ l i j, d i (ξ l j) = 0)
    (dc : ∀ l i, d i (c l) = -(N * ξ l i * s l))
    (ds : ∀ l i, d i (s l) = N * ξ l i * c l)
    (hor : ∀ i, i ≠ v → (∑ j, d j (M i j)) = (-2 : ℝ) • g i)
    (leading : ∀ i j, ∑ l, (α l * principal v (ξ l) i) * (α l * principal v (ξ l) j) =
      M i j + if i = j then κ • ρ else 0)
    (i : I) :
    let P := waves d v t α c s
    g i + (∑ l, meanForce d (P l) i) +
      d i ((1 / 4 : ℝ) • (∑ l, ∑ j, P l j ^ 2) - (κ / 2) • ρ) =
    (if i = v then g v + (1 / 2 : ℝ) • (∑ j, d j (M v j)) else 0) +
      (1 / 2 : ℝ) • (∑ j, d j (t ^ 2 * secondOrder d v α ξ i j +
        t ^ 4 * fourthOrder d v α i j)) := by
  let R := fun i j => t ^ 2 * secondOrder d v α ξ i j + t ^ 4 * fourthOrder d v α i j
  refine stress_balance d v leib κ g M R ρ (waves d v t α c s) ?_ hor ?_ i
  · intro l
    cases l <;> exact potential_solenoidal d v comm _
  · intro i j
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp only [waves, Sum.elim_inl, Sum.elim_inr,
      fun l => potential_pair d v leib t N (c l) (s l) (α l) (ξ l)
        inv (circle l) dt dN (dξ l) (dc l) (ds l) i j]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, leading]
    unfold R secondOrder fourthOrder
    simp only [Finset.mul_sum, add_assoc]

end NavierStokes.Stress
