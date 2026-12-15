module

public import NavierStokes.BoundaryDirection.Packet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A common bound for the three coefficients in a corrected layer -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k n : ℕ} {A B M : ℝ}
  {F G U : SpaceTime d → Point d} {u : SpaceTime d → ℝ}

def Partner.weaken (P : Partner D J n A F) (hn : k ≤ n) (hb : A ≤ B) :
    Partner D J k B F where
  U := P.U
  p := P.p
  smoothU := P.smoothU
  smoothP := P.smoothP
  zeroU := P.zeroU
  zeroP := P.zeroP
  div := P.div
  normal := P.normal
  identity := P.identity
  boundU z hz := ((P.boundU z hz).lower hn).mono hb
  boundP z hz := ((P.boundP z hz).lower hn).mono hb

def weakenProjected {g : SpaceTime d → ℝ} (P : Projected D J n A F g)
    (hn : k ≤ n) (hb : A ≤ B) : Projected D J k B F g where
  U := P.U
  p := P.p
  smoothU := P.smoothU
  smoothP := P.smoothP
  zeroU := P.zeroU
  zeroP := P.zeroP
  div := P.div
  normal := P.normal
  identity := P.identity
  boundU z hz := ((P.boundU z hz).lower hn).mono hb
  boundP z hz := ((P.boundP z hz).lower hn).mono hb

structure Linked (D : Domain d) (J : Set ℝ) (k : ℕ)
    (B : ℝ) (F : SpaceTime d → Point d) where
  main : Tangent D J k F B
  outer : Partner D J k B F
  repair : Tangent D J k (along D outer.U) B

namespace Linked

def weaken (P : Linked D J n A F) (hn : k ≤ n) (hb : A ≤ B) :
    Linked D J k B F where
  main := (P.main.lower hn).mono hb
  outer := P.outer.weaken hn hb
  repair := (P.repair.lower hn).mono hb

theorem build [NeZero d] (D : Domain d) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), k ≤ n ∧ 1 ≤ C ∧ ∀ {J : Set ℝ} {F : SpaceTime d → Point d} {B : ℝ},
      IsCompact J → 0 ≤ B → Tangent D J n F B → Nonempty (Linked D J k (C*B) F) := by
  obtain ⟨n,C,hC,h⟩ := partner_exists D k
  obtain ⟨L,hL,hl⟩ := along_bound D k
  have hC' := zero_le_one.trans hC
  let R := 1+C+L*C
  have hR : 1 ≤ R := by unfold R;linarith [show 0 ≤ L*C by positivity]
  refine ⟨max k n,R,le_max_left ..,hR,?_⟩
  intro J F B hJ hB hf
  obtain ⟨P⟩ := h hJ hB (hf.lower (le_max_right ..))
  have hh : C ≤ R := by unfold R;linarith [show 0 ≤ L*C by positivity]
  refine ⟨(hf.lower (le_max_left ..)).mono (le_mul_of_one_le_left hB hR),
    P.weaken le_rfl (mul_le_mul_of_nonneg_right hh hB),?_⟩
  refine (hl P.active).mono ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold R;linarith) hB

end Linked

namespace Tone

def tail (a : Tone) : Tone := ⟨a.n,a.odd,a.u/Layers.root a.n⟩

theorem tail_signal (a : Tone) : Layers.radialTail a.first 0 = a.tail.signal := by
  rw [a.first_tail,Layers.peel_wall]
  rfl

end Tone

theorem Tangent.neg (h : Tangent D J k F B) : Tangent D J k (fun z => -F z) B :=
  ⟨h.toActive.neg,fun t x hx => by rw [inner_neg_right,h.tangent t x hx,neg_zero]⟩

variable (T : D.TubeWidth)

def curvature (U F : SpaceTime d → Point d) (z : SpaceTime d) :=
  T.bend (sectionAt F) z.1 z.2 - inward D U z • F z

theorem curvature_bound (k : ℕ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {U F : SpaceTime d → Point d} {B : ℝ},
      IsCompact J → ContDiff ℝ ∞ U → NormalOuter.BoundOn D J (k+1) U M →
      0 ≤ B → Tangent D J (k+1) F B → Tangent D J k (curvature T U F) (C*B) := by
  obtain ⟨L,hL,hl⟩ := Tangent.bend_bound T k
  obtain ⟨C,hC,hc⟩ := Tangent.inward_weight D (k+1)
  refine ⟨L+C*M,by positivity,?_⟩
  intro J U F B hJ hu hb hB hf
  rw [add_mul]
  exact (hl hB hf).sub ((hc hJ hu hM hb hB hf).lower (Nat.le_succ _))

end NavierStokes.BoundaryDirection
