module

public import NavierStokes.BoundaryLocal.EllipticStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Mixed estimates for the spatially unprojected elliptic right-hand side -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong

variable {d : ℕ} [NeZero d] (D : Domain d) (M : ℕ → ℕ → ℝ)

theorem elliptic_jet_bound (k j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {B : ℝ → HilbertMap D.VGraph D.Velocity}
        {I : Set ℝ} {w : ℝ → D.VGraph} {f : D.Path} {t R : ℝ},
      LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion B I w f →
      DriftJet D B I M → t ∈ I → JetBound (j+k+1) w t R → JetBound (j+k) f t R →
      (∀ l ≤ k, SobolevJet D l (j+k) f I t R) →
      SobolevJet D k j (ellipticRhs D B w f) I t (C*R) := by
  induction k generalizing j with
  | zero =>
    let C := ‖D.vectorSobolev0‖ * (1 + (2^j * M 0 j + ‖D.massInclusion‖) + ‖D.massInclusion‖)
    refine ⟨max C 1,le_max_right _ _,?_⟩
    intro B I w f t R h hB ht hw hf _
    apply (h.elliptic_base hB ht hw hf).mono
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.nonneg)
    unfold C
    exact le_of_eq (by ring)
  | succ k ih =>
    obtain ⟨C,_,hC⟩ := ih (j+1)
    let L := ‖D.stokesVelocityLift k‖ * C
    let A := 1 + 2^j * M (k+1) j * L + ‖D.vectorSobolevLower (Nat.le_succ (k+1))‖*L
    refine ⟨max A 1,le_max_right _ _,?_⟩
    intro B I w f t R h hB ht hw hf hg
    have he := hC h hB ht (hw.lower (by omega)) (hf.lower (by omega))
      fun l hl => (hg l (by omega)).time (by omega)
    have hv := he.velocity h ht
    apply (h.elliptic_step hB ht hv ((hg _ le_rfl).time (Nat.le_add_right _ _))).mono
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.nonneg)
    unfold A L
    exact le_of_eq (by ring)

theorem interior_jet_bound (k j : ℕ) :
    ∃ N : ℕ, ∀ M : ℕ → ℕ → ℝ, (∀ k j, 0 ≤ M k j) → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {B : ℝ → HilbertMap D.VGraph D.Velocity} {a b δ R : ℝ}
        {w : ℝ → D.VGraph} {f : D.Path},
      LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion B (Ioo a b) w f →
      DriftJet D B (Ioo a b) M →
      (∀ z ∈ Ioo a b, ‖w z‖ ≤ R ∧ JetBound (j+k+1) f z R ∧
        ∀ l ≤ k, SobolevJet D l (j+k) f (Ioo a b) z R) →
      0 < δ → δ ≤ 1 → ∀ t ∈ Ioo a b, a+δ ≤ t →
      SobolevJet D k j (ellipticRhs D B w f) (Ioo a b) t (C*δ⁻¹^N*R) := by
  obtain ⟨N,hN⟩ := time_jet_bound (V := D.VGraph) (H := D.Velocity) (j+k+1)
  refine ⟨N,fun M hM => ?_⟩
  obtain ⟨A,hA,ha⟩ := hN _ (hM 0 (j+k+1))
  obtain ⟨C,hC,hc⟩ := elliptic_jet_bound D M k j
  refine ⟨C*A,one_le_mul_of_one_le_of_one_le hC hA,?_⟩
  intro B a b δ R w f h hB hg hδ hl t ht hgap
  have hw := ha D.massInclusion_compact D.massInclusion_injective hB.smooth h
    (hB.base _) (fun z hz => ⟨(hg z hz).1,(hg z hz).2.1⟩) hδ hl t ht hgap
  obtain ⟨hr,hf,he⟩ := hg t ht
  have le : R ≤ A * δ⁻¹^N * R :=
    le_mul_of_one_le_left ((norm_nonneg _).trans hr)
      (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ ((one_le_inv₀ hδ).mpr hl)))
  apply (hc h hB ht hw ((hf.lower (Nat.le_succ _)).mono le)
    (fun l hl => (he l hl).mono le)).mono
  exact le_of_eq (by ring)

end NavierStokes.Linear
