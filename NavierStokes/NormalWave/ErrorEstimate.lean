module

public import NavierStokes.NormalWave.Interaction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform error estimate for the wall interaction

Every term in the remainder has a demodulated gradient error as one factor.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain Complex
open scoped ComplexConjugate

variable {D : Domain d} {k : ℕ} {A : ℝ}

theorem error_estimate (e : Point d) (V : Fin d → SpaceTime d → ℝ)
    (hA : 0 ≤ A) (hv : ∀ i, Envelope D k (V i) A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : SpaceTime d → ℝ} {M B R : ℝ} {L : Set (SpaceTime d)},
      1 ≤ M → 0 ≤ B → Envelope D k a B →
      ∀ Y : Pair D e a k L M R B, Envelope D k (Y.error V) (C * B^2 * M⁻¹) := by
  obtain ⟨N,hN,hn⟩ := coordN_bound D k
  obtain ⟨Q,hQ,hq⟩ := oscillation_estimate D e k
  let G := 1+2^k*Q*2
  let H := d * (2^k*N*G)
  let T := G + 2^k*N*H
  let W := 2^k*T + 2^k*H*(T+2^k*A)
  have hG : 0 ≤ G := by unfold G; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  refine ⟨d * (W+W),by positivity,?_⟩
  intro a M B R L hM hB ha Y
  have h₁ (i : Fin d) : Envelope D k (coordN D i) N :=
    ⟨coordN_smooth D i,fun z _ => hn i z⟩
  have hg (i : Fin d) : Envelope D k (Y.demod i) (G*B*M⁻¹) :=
    Y.demod_bound hM (hq M hM) i
  have hr : Envelope D k Y.normalError (H*B*M⁻¹) := by
    apply (Envelope.sum (fun i => (h₁ i).complex.mul (hg i))).mono
    unfold H
    exact le_of_eq (by ring)
  have ht (i : Fin d) : Envelope D k (Y.tangentError i) (T*B*M⁻¹) := by
    apply ((hg i).sub ((h₁ i).complex.mul hr)).mono
    unfold T
    exact le_of_eq (by ring)
  have hs (i : Fin d) : Envelope D k (Y.tangentError i) (T*B) :=
    (ht i).mono (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hM))
  have hw (i : Fin d) : Envelope D k (Y.cross V i) (W*B^2*M⁻¹) := by
    apply ((ha.complex.mul (ht i)).sub
      (hr.conj.mul ((hs i).sub (ha.complex.mul (hv i).complex).imag))).mono
    unfold W
    exact le_of_eq (by ring)
  apply (Envelope.sum (fun i => (hw i).extract.basis i)).mono
  exact le_of_eq (by ring)

end NavierStokes.NormalWave
