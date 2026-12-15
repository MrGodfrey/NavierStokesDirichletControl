module

public import NavierStokes.BoundaryDirection.Window
public import NavierStokes.NormalWave.Localize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth inputs to the travelling-wave construction -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection.Patch

open Domain Linear NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
  [Fintype (Index D z)] (S : Patch T z Γ)
  {a b σ : ℝ} (W : Window a b) {G : SpaceTime d → Point d}

def input (G : SpaceTime d → Point d) (m : Mode D z) :=
  amplitude S.toFrame m (S.cutoff W) (traceField T G)

theorem input_smooth (hG : ContDiff ℝ ∞ G) (m : Mode D z) :
    ContDiff ℝ ∞ (S.input W G m) :=
  amplitude_smooth _ m (S.cutoff_smooth W) (traceField_smooth _ hG)

theorem input_support (G : SpaceTime d → Point d) (m : Mode D z) :
    tsupport (S.input W G m) ⊆ W.span ×ˢ tsupport S.χ :=
  (amplitude_support _ _ _ _).trans (S.cutoff_support W)

theorem input_bound {J : Set ℝ} (hJ : IsCompact J) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b σ R : ℝ} (W : Window a b)
      {G : SpaceTime d → Point d}, 0 < σ → σ ≤ 1 → σ ≤ W.left → σ ≤ W.right →
      W.span ⊆ J → 0 ≤ R → ContDiff ℝ ∞ G →
      (∀ t ∈ W.span, ∀ x ∈ frontier D.carrier, JetBound k G (t,x) R) →
      ∀ m, Bounded k (S.input W G m) (C * σ⁻¹^k * (1+R)) := by
  obtain ⟨L,hL,hl⟩ := traceField_bound T hJ k
  obtain ⟨B,hB,hb⟩ := S.cutoff_bound k
  choose A hA ha using fun m => amplitude_bound S.toFrame m S.bounded k
  let C := ∑ m, A m
  have hC : 0 ≤ C := Finset.sum_nonneg fun m _ => hA m
  refine ⟨1+C*B*(1+L),le_add_of_nonneg_right (by positivity),?_⟩
  intro a b σ R W G hσ hs h₁ h₂ hJ' hR hG hg m p
  have hh := S.cutoff_support W
  have ht := ha m (S.cutoff_smooth W) (traceField_smooth T hG)
    (fun _ hp => (hh hp).2) (by positivity) (mul_nonneg hL hR) (hb W hσ hs h₁ h₂)
    (fun _ hp => hl hG (hJ' (hh hp).1) (S.inside (hh hp).2).2 (hg _ (hh hp).1)) p
  have hu : A m ≤ C := Finset.single_le_sum (f := A) (fun i _ => hA i) (Finset.mem_univ m)
  have hv : 1+L*R ≤ (1+L)*(1+R) := by
    rw [show (1+L)*(1+R) = 1+L*R+(L+R) by ring]
    exact le_add_of_nonneg_right (by positivity)
  apply ht.mono
  calc
    _ ≤ C * (B * σ⁻¹^k) * ((1+L)*(1+R)) := by gcongr
    _ = C * B * (1+L) * σ⁻¹^k * (1+R) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

theorem input_exact {p : SpaceTime d} (hx : p.2 ∈ frontier D.carrier)
    (hs : G p ≠ 0 → p ∈ W.active ×ˢ S.inner)
    (A : Band D z → Point d) (F : Band D z → ℝ) (R : Mode D z → Point d)
    (he : ∀ m, (F (m,false) - F (m,true)) • A (m,false) +
        (F (m,false) + F (m,true)) • A (m,true) =
        S.input W G m p ^ 2 • direction D (orient m) p.2 + R m) :
    average bandTone A F =
      project (D.normal p.2) (G p) + ∑ m, (denom (frequency m))⁻¹ • R m := by
  rw [← traceField_wall T _ hx]
  apply average_eq S.toFrame (χ := S.cutoff W) hx (traceField_tangent _ _ hx) _ _ _ _ he
  intro hn
  have h := hs (fun h => hn (by rw [traceField_wall T _ hx,h,map_zero]))
  exact ⟨(S.inside (S.supported h.2)).1,S.cutoff_one W h⟩

end NavierStokes.BoundaryDirection.Patch
