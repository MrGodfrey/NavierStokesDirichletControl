module

public import NavierStokes.Stress.SmoothRemainder

/-!
# Smooth compact stress, starting from a symmetric tensor

Step 2 of lem:compactstress, in both dimensions. The input includes the
tensor supplied by Step 1 and a cutoff. There are no derivative rules,
phase equations or remainder estimates among the input hypotheses.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

/-- The same fields are retained when a normalized construction is rescaled. -/
structure StressFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I J : Type*) where
  ψ : ℝ → J → Smooth E
  P : ℝ → J → I → Smooth E
  p : ℝ → Smooth E
  F : Smooth E
  err : ℝ → I → Smooth E

/-- Uniform bound over all components, spacetime points and orders through k. -/
def StressFamily.ErrorBound {J : Type*} (w : StressFamily E I J) (k : ℕ) (A : ℝ) : Prop :=
  ∀ N : ℝ, 1 ≤ N → ∀ i, ∀ n ≤ k, ∀ x,
    ‖iteratedFDeriv ℝ n (w.err N i).val x‖ ≤ (N⁻¹) ^ 2 * A

/-- The support and equations in eq:stressvert for fixed witnesses. -/
structure StressFamily.Valid {J : Type*} [Fintype J] (w : StressFamily E I J)
    (a : Axes E I) (v : I) (K : Set E) (g : I → Smooth E) : Prop where
  hF : Supported K w.F
  hψ : ∀ N l, Supported K (w.ψ N l)
  eqP : ∀ N l, w.P N l = potential a.d v (w.ψ N l)
  hP : ∀ N l i, Supported K (w.P N l i)
  divP : ∀ N l, ∑ i, a.d i (w.P N l i) = 0
  hp : ∀ N, Supported K (w.p N)
  herr : ∀ N i, Supported K (w.err N i)
  balance : ∀ N : ℝ, 1 ≤ N → ∀ i,
    g i + (∑ l, meanForce a.d (w.P N l) i) + a.d i (w.p N) =
      (if i = v then w.F else 0) + w.err N i
  estimate : ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ w.ErrorBound k A
  mode : ∀ l, ∃ (ξ : I → ℝ) (q : Bool) (α : Smooth E), Supported K α ∧
    ∀ N, w.ψ N l = const N⁻¹ * const N⁻¹ * α *
      (if q then sin (a.phase N ξ) else cos (a.phase N ξ))

/-- The conclusion of eq:stressvert with the entire family produced at
once, on a common support K. F is independent of N. -/
def CompactStress (a : Axes E I) (v : I) (K : Set E) (g : I → Smooth E)
    (J : Type*) [Fintype J] : Prop :=
  ∃ w : StressFamily E I J, w.Valid a v K g

abbrev WaveIndex (L : Type*) := (L × L) ⊕ (L × L)

set_option maxHeartbeats 800000 in
theorem SmoothFrame.compactStress {v : I} {κ : ℝ} (b : SmoothFrame E I L v κ)
    (a : Axes E I) {K : Set E} (hK : IsCompact K)
    (g : I → Smooth E) (hg : ∀ i, Supported K (g i))
    (M : I → I → Smooth E) (hM : ∀ i j, Supported K (M i j))
    (hs : ∀ i j, M i j = M j i)
    (hor : ∀ i, i ≠ v → (∑ j, a.d j (M i j)) = (-2 : ℝ) • g i)
    (χ : Smooth E) (hχ : Supported K χ) (hc : ∀ i j, χ * M i j = M i j) :
    CompactStress a v K g (WaveIndex L) := by
  let α := b.α M χ
  let c := fun N (l : L × L) => cos (a.phase N (b.freq l.2))
  let s := fun N (l : L × L) => sin (a.phase N (b.freq l.2))
  let t := fun N : ℝ => (const N⁻¹ : Smooth E)
  let ψ := fun N => Sum.elim (fun l => t N * t N * α l * c N l)
    (fun l => t N * t N * α l * s N l)
  let P := fun N => waves a.d v (t N) α (c N) (s N)
  let p := fun N => (1 / 4 : ℝ) • (∑ l, ∑ j, P N l j ^ 2) - (κ / 2) • b.ρ M χ
  let F := g v + halfDiv a.d M v
  let B := secondOrder a.d v α b.ξ
  let C := fourthOrder a.d v α
  let err := fun N => halfDiv a.d (fun i j => t N ^ 2 * B i j + t N ^ 4 * C i j)
  have hα : ∀ l, Supported K (α l) := b.supported_α M χ hK.isClosed hM hχ
  have hψ (N : ℝ) (l : WaveIndex L) : Supported K (ψ N l) := by
    apply supported_of_off hK.isClosed
    intro x hx
    cases l <;> simp [ψ, fun k => (hα k).off x hx]
  have eqP (N : ℝ) (l : WaveIndex L) : P N l = potential a.d v (ψ N l) := by
    cases l <;> rfl
  have hP (N : ℝ) (l : WaveIndex L) (i : I) : Supported K (P N l i) := by
    rw [eqP]
    exact a.supported_potential v hK.isClosed (hψ N l) i
  have hB := a.supported_halfDiv hK.isClosed (a.supported_second v hK.isClosed hα b.ξ)
  have hC := a.supported_halfDiv hK.isClosed (a.supported_fourth v hK.isClosed hα)
  refine ⟨⟨ψ, P, p, F, err⟩, ⟨?_, hψ, eqP, hP, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals try dsimp only
  · apply supported_of_off hK.isClosed
    intro x hx
    simp [F, (hg v).off x hx, (a.supported_halfDiv hK.isClosed hM v).off x hx]
  · intro N l
    rw [eqP]
    exact potential_solenoidal a.d v a.d_comm _
  · intro N
    apply supported_of_off hK.isClosed
    intro x hx
    have hz (l i) := (hP N l i).off x hx
    simp [p, hz, (b.supported_ρ M χ hK.isClosed hM hχ).off x hx]
  · intro N i
    apply supported_of_off hK.isClosed
    intro x hx
    unfold err
    rw [halfDiv_remainder a.d B C (t N) N⁻¹ (const_mul _)]
    simp [B, C, (hB i).off x hx, (hC i).off x hx]
  · intro N hn i
    exact wave_balance a.d v a.d_mul a.d_comm κ g M (b.ρ M χ) (t N) (const N)
      α (c N) (s N) b.ξ (const_inv N hn) (fun _ => circle _)
      (fun j => a.d_const j _) (fun j => a.d_const j _) (fun _ j _ => a.d_const j _)
      (fun l => a.d_cos N (b.freq l.2)) (fun l => a.d_sin N (b.freq l.2))
      hor (b.smooth_leading M χ hs hc) i
  · exact remainder_estimate a.d B C hK hB hC
  · intro l
    cases l with
    | inl k => exact ⟨b.freq k.2, false, α k, hα k, fun _ => rfl⟩
    | inr k => exact ⟨b.freq k.2, true, α k, hα k, fun _ => rfl⟩

/-- Two spatial directions with the last one vertical. -/
theorem planar_compactStress (a : Axes E (Fin 2)) {K : Set E} (hK : IsCompact K)
    (g : Fin 2 → Smooth E) (hg : ∀ i, Supported K (g i))
    (M : Fin 2 → Fin 2 → Smooth E) (hM : ∀ i j, Supported K (M i j))
    (hs : ∀ i j, M i j = M j i)
    (hor : ∀ i, i ≠ 1 → (∑ j, a.d j (M i j)) = (-2 : ℝ) • g i)
    (χ : Smooth E) (hχ : Supported K χ) (hc : ∀ i j, χ * M i j = M i j) :
    CompactStress a 1 K g (WaveIndex (Fin 3)) :=
  (planarFrame E).compactStress a hK g hg M hM hs hor χ hχ hc

/-- Three spatial directions with the last one vertical. -/
theorem spatial_compactStress (a : Axes E (Fin 3)) {K : Set E} (hK : IsCompact K)
    (g : Fin 3 → Smooth E) (hg : ∀ i, Supported K (g i))
    (M : Fin 3 → Fin 3 → Smooth E) (hM : ∀ i j, Supported K (M i j))
    (hs : ∀ i j, M i j = M j i)
    (hor : ∀ i, i ≠ 2 → (∑ j, a.d j (M i j)) = (-2 : ℝ) • g i)
    (χ : Smooth E) (hχ : Supported K χ) (hc : ∀ i j, χ * M i j = M i j) :
    CompactStress a 2 K g (WaveIndex (Fin 9)) :=
  (spatialFrame E).compactStress a hK g hg M hM hs hor χ hχ hc

end
end NavierStokes.Stress
