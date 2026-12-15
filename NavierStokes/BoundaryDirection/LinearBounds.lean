module

public import NavierStokes.BoundaryDirection.LinearApply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative linear step for any synthesized family

Fix the number of mixed derivatives first. All three final norms are controlled by the same cost coefficient.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

variable {σ r : ℝ}

def LinearStep.enlarge {B : Background d} {x : D.VGraph} {h S T L S' T' L' : ℝ}
    {G E : SpaceTime d → Point d} {k : ℕ} (H : LinearStep D B a h σ x G E k S T L)
    (hS : S ≤ S') (hT : T ≤ T') (hL : L ≤ L') : LinearStep D B a h σ x G E k S' T' L' where
  u := H.u
  e := H.e
  U := H.U
  initial := H.initial
  state := H.state.mono hS
  div := H.div
  pressure := H.pressure
  trace := H.trace
  terminal t ht := ⟨(H.terminal t ht).1,(H.terminal t ht).2.trans hT⟩
  tail := H.tail
  smooth := H.smooth
  values := H.values
  jets t ht y hy := (H.jets t ht y hy).mono hL

variable [NeZero d] {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
  [Fintype (Index D z)]

set_option maxHeartbeats 900000 in
theorem Patch.apply_linear (S : Patch T z Γ) (B : Background d) (hd : d = 2 ∨ d = 3)
    (p q : ℝ) (k : ℕ) (N : ℕ → ℕ) :
    ∃ (L : ℝ) (n : ℕ), 1 ≤ L ∧ ∀ {a h σ r R M : ℝ} {K : Set (Point d)} {x : D.VGraph}
      {u : ℝ → D.gradientGraph (Point d)} {e : D.Path} {G : SpaceTime d → Point d}
      (H₀ : Step D B K a h σ x u e G (R*r) N) (hσ : 0 < σ) (hs : σ ≤ h/12)
      (H : Family S (Window.shrinking a hσ hs) G (3*k+2*d+4) M (r*σ)),
      (∃ w, u = totalJet D ⟨G,H₀.smooth⟩ w) → p ≤ a → a+h ≤ q → h ≤ 1 →
      0 ≤ r → 1 ≤ R →
      Nonempty (LinearStep D B a h σ x G H.error k (L*(R*r)*σ⁻¹)
        (L*(R*r)*Real.sqrt σ) (L*(R*r)*σ⁻¹^n)) := by
  let l := 3*k+2*d+3
  obtain ⟨A,hA,h₁⟩ := S.prepare_linear B p q l (by unfold l; omega)
  obtain ⟨C,hC,m,h₂⟩ := WallEvolution.regular D B hd p q k
  let j := Patch.order N l + 1
  let L := C*2^m*A
  have hL : A ≤ L := le_mul_of_one_le_left (zero_le_one.trans hA)
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num)))
  refine ⟨L,m+j,hA.trans hL,?_⟩
  intro a h σ r R M K x u e G H₀ hσ hs H hw hp hq hh hr hR
  obtain ⟨v,s,hv,ht,hg⟩ := h₁ H₀ hσ hs H hw hp hq hh hr hR
  let F := wallField H₀.smooth H
  have hi := (one_le_inv₀ hσ).mpr (by linarith)
  have h₃ : 0 ≤ A*(R*r) := by positivity
  have hv' := hv.mono (mul_le_mul_of_nonneg_left
    ((pow_one σ⁻¹).symm.le.trans (pow_le_pow_right₀ hi (show 1 ≤ j by unfold j; omega))) h₃)
  have hg' (t) (ht' : t ∈ Icc a (a+h)) (y) (hy : y ∈ closure D.carrier) :
      JetBound l F.field (t,y) (A*(R*r)*σ⁻¹^j) :=
    (hg t ht' y hy).mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi (Nat.le_succ _)) h₃)
  obtain ⟨U,hU,he,hj⟩ := h₂ hv' hp hq (by linarith) hg' (δ := σ/2) (s := a+29*h/32)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hL' := mul_le_mul_of_nonneg_right hL (show 0 ≤ R*r by positivity)
  refine ⟨totalJet D F v,s,U,hv.initial,hv.state.mono
    (mul_le_mul_of_nonneg_right hL' (by positivity)),hv.div,hv.pressure,?_,?_,
    hv.tail (by linarith) (by linarith) ?_,hU,he,?_⟩
  · intro t
    obtain ⟨z,hz,hz'⟩ := total_trace D F v t
    refine ⟨z,hz,hz'.trans ?_⟩
    filter_upwards [D.ae_boundary] with y hy
    exact congrArg (G (t,y) + ·) (H.correction_wall t hy)
  · intro t ht'
    exact ⟨(ht t ht').1,(ht t ht').2.trans
      (mul_le_mul_of_nonneg_right hL' (Real.sqrt_nonneg _))⟩
  · intro t ht' y
    have hz : G (t,y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hn => by
        have hc := (H₀.support hn).1.2
        change t ≤ a+7*h/8 at hc
        linarith)
    change G (t,y) + H.correction (t,y) = _
    rw [hz,zero_add,H.correction_off (by
      rw [Window.shrinking_span]; exact fun h => ht'.not_ge h.2)]
  intro t ht' y hy
  refine (hj t ht' y hy).mono (le_of_eq ?_)
  unfold L
  rw [inv_div,div_eq_mul_inv,mul_pow,pow_add]
  ring

end NavierStokes.BoundaryDirection
