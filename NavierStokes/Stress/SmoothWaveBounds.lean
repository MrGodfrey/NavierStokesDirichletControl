module

public import NavierStokes.Stress.SmoothBalance
public import NavierStokes.Stress.SmoothGrowth

/-!
# Mixed derivatives of actual compact oscillatory waves

The time direction τ is annihilated by all spatial coordinates. For any
ordered list of mixed derivatives, only spatial entries count toward the
power of N. The fixed-coefficient result can also be used with varying
amplitudes given the corresponding slow bounds.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type*} [DecidableEq I]

/-- The list entry none denotes slow time. -/
def spatialWeight : Option I → ℕ
  | none => 0
  | some _ => 1

namespace Axes

variable (a : Axes E I) (τ : E)

def spacetimeD : Option I → Smooth E →ₗ[ℝ] Smooth E
  | none => D τ
  | some i => a.d i

theorem spacetimeD_mul (j : Option I) (f g : Smooth E) :
    a.spacetimeD τ j (f * g) =
      a.spacetimeD τ j f * g + f * a.spacetimeD τ j g := by
  cases j <;> exact D_mul _ _ _

theorem supported_mixed {K : Set E} (js : List (Option I)) {f : Smooth E}
    (hf : Supported K f) : Supported K (mixed (a.spacetimeD τ) js f) := by
  induction js generalizing f with
  | nil => exact hf
  | cons j js ih =>
    apply ih
    cases j <;> exact hf.D _

theorem slow_of_supported {K : Set E} (hK : IsCompact K) {α : Smooth E}
    (hα : Supported K α) : Slow (a.spacetimeD τ) ev (fun _ => α) := by
  intro js
  let f := mixed (a.spacetimeD τ) js α
  have hf : Supported K f := a.supported_mixed τ js hα
  obtain ⟨C, hc, bd⟩ := (hf.compact hK).exists_bound_iteratedFDeriv (regular f) 0
  refine ⟨C, hc, fun _ _ x => ?_⟩
  change |f.val x| ≤ _
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] using
    bd 0 le_rfl x

variable [Fintype I]

def quadrature (ξ : I → ℝ) (q : Bool) (N : ℝ) : Smooth E :=
  if q then sin (a.phase N ξ) else cos (a.phase N ξ)

theorem quadrature_bounded (ξ : I → ℝ) (q : Bool) : Growth ev 0 (a.quadrature ξ q) := by
  refine ⟨1, zero_le_one, fun N _ x => ?_⟩
  rw [pow_zero, mul_one]
  cases q
  · exact Real.abs_cos_le_one ((a.phase N ξ).val x)
  · exact Real.abs_sin_le_one ((a.phase N ξ).val x)

theorem d_time_phase (ht : ∀ i, a.coord i τ = 0) (N : ℝ) (ξ : I → ℝ) :
    D τ (a.phase N ξ) = 0 := by
  apply Smooth.ext
  intro x
  change fderiv ℝ (a.angle N ξ) x τ = 0
  rw [ContinuousLinearMap.fderiv]
  simp [angle, sum_apply, ht]

def signedFrequency (ξ : I → ℝ) (q : Bool) : Option I → ℝ
  | none => 0
  | some i => if q then ξ i else -ξ i

theorem d_quadrature (ht : ∀ i, a.coord i τ = 0) (ξ : I → ℝ)
    (q : Bool) (j : Option I) (N : ℝ) :
    a.spacetimeD τ j (a.quadrature ξ q N) =
      (N ^ spatialWeight j * signedFrequency ξ q j) • a.quadrature ξ (!q) N := by
  cases j with
  | none =>
    cases q <;> simp [spacetimeD, quadrature, signedFrequency, D_sin, D_cos,
      a.d_time_phase τ ht]
  | some i =>
    apply Smooth.ext
    intro x
    cases q <;> simp [spacetimeD, quadrature, signedFrequency, spatialWeight,
      a.d_sin, a.d_cos, smul_eq_mul]

theorem compact_mode_growth (ht : ∀ i, a.coord i τ = 0) (ξ : I → ℝ)
    (α : ℝ → Smooth E) (hα : Slow (a.spacetimeD τ) ev α)
    (q : Bool) (v i : I) (js : List (Option I)) :
    let ψ := fun N : ℝ => (N⁻¹ ^ 2) • (α N * a.quadrature ξ q N)
    Growth ev (order spatialWeight js)
      (fun N => mixed (a.spacetimeD τ) js (potential a.d v (ψ N) i)) ∧
    Growth ev (order spatialWeight js)
      (fun N => mixed (a.spacetimeD τ) js
        (verticalInput (a.spacetimeD τ) some (ψ N))) := by
  have hu (ks : List (Option I)) :=
    phase_growth (a.spacetimeD τ) ev spatialWeight (a.spacetimeD_mul τ)
      (a.quadrature ξ) (signedFrequency ξ) (a.quadrature_bounded ξ)
      (a.d_quadrature τ ht ξ) ks α hα q
  exact ⟨potential_growth (a.spacetimeD τ) some ev spatialWeight (fun _ => rfl)
      _ hu v i js,
    vertical_input_growth (a.spacetimeD τ) some ev spatialWeight (fun _ => rfl)
      _ hu js⟩

/-- Uses the very same product and reciprocal factors as waves in the
compact stress theorem. -/
theorem fixed_mode_growth (ht : ∀ i, a.coord i τ = 0) (ξ : I → ℝ)
    {K : Set E} (hK : IsCompact K) {α : Smooth E} (hα : Supported K α)
    (q : Bool) (v i : I) (js : List (Option I)) :
    let ψ := fun N : ℝ => const N⁻¹ * const N⁻¹ * α * a.quadrature ξ q N
    Growth ev (order spatialWeight js)
      (fun N => mixed (a.spacetimeD τ) js (potential a.d v (ψ N) i)) ∧
    Growth ev (order spatialWeight js)
      (fun N => mixed (a.spacetimeD τ) js
        (verticalInput (a.spacetimeD τ) some (ψ N))) := by
  have eq (N : ℝ) : const N⁻¹ * const N⁻¹ * α * a.quadrature ξ q N =
      (N⁻¹ ^ 2) • (α * a.quadrature ξ q N) := by
    rw [mul_assoc, mul_assoc, const_mul, const_mul, smul_smul, pow_two]
  simp only [eq]
  exact a.compact_mode_growth τ ht ξ (fun _ => α) (a.slow_of_supported τ hK hα) q v i js

/-- The gradient potential and the scalar vertical input inherit the support
of ψ. Their Poisson equation holds on the entire ambient spacetime. -/
theorem vertical_representation (v : I) {K : Set E} (hK : IsClosed K)
    {ψ : Smooth E} (hψ : Supported K ψ) :
    let φ := -a.d v ψ
    let H := ∑ j, a.d j (a.d j ψ)
    Supported K φ ∧ Supported K H ∧
    (∀ i, potential a.d v ψ i = a.d i φ + if i = v then H else 0) ∧
    (∑ j, a.d j (a.d j φ)) = -a.d v H := by
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · apply supported_of_off hK
    intro x hx
    simp [(hψ.d a v).off x hx]
  · apply supported_of_off hK
    intro x hx
    simp [fun j => ((hψ.d a j).d a j).off x hx]
  · simp only [map_neg, map_sum, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [a.d_comm v j, a.d_comm v j]

end Axes

/-- The estimate applies to the actual fields realizing the stress balance,
with a common frequency-independent amplitude and phase for each mode. -/
theorem StressFamily.Valid.mode_growth [Fintype I] {J : Type*} [Fintype J]
    {w : StressFamily E I J} {a : Axes E I} {v : I} {K : Set E} {g : I → Smooth E}
    (h : w.Valid a v K g) (hK : IsCompact K) (τ : E) (ht : ∀ i, a.coord i τ = 0)
    (l : J) (i : I) (js : List (Option I)) :
    Growth ev (order spatialWeight js)
      (fun N => mixed (a.spacetimeD τ) js (w.P N l i)) ∧
    Growth ev (order spatialWeight js)
      (fun N => mixed (a.spacetimeD τ) js
        (verticalInput (a.spacetimeD τ) some (w.ψ N l))) := by
  obtain ⟨ξ, q, α, hα, e⟩ := h.mode l
  simp only [h.eqP, e]
  exact a.fixed_mode_growth τ ht ξ hK hα q v i js

end
end NavierStokes.Stress
