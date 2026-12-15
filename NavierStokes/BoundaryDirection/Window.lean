module

public import NavierStokes.BoundaryDirection.Patch
public import NavierStokes.BoundaryLocal.Ramp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cutoffs for ordinary and shrinking control intervals -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Boundary

structure Window (a b : ℝ) where
  s : ℝ
  l : ℝ
  left : ℝ
  right : ℝ
  start : a < s - left
  stop : l + right < b
  ordered : s ≤ l
  pos : 0 < left
  positive : 0 < right

variable {a b t σ h : ℝ}

namespace Window

variable (W : Window a b)

def active := Icc W.s W.l
def span := Icc (W.s - W.left) (W.l + W.right)
def pulse := ramp (W.s - W.left) W.left - ramp W.l W.right

theorem inner : W.active ⊆ W.span :=
  Icc_subset_Icc (sub_le_self _ W.pos.le) (le_add_of_nonneg_right W.positive.le)

theorem outer : W.span ⊆ Ioo a b :=
  fun _ ht => ⟨W.start.trans_le ht.1,ht.2.trans_lt W.stop⟩

theorem smooth : ContDiff ℝ ∞ W.pulse := (ramp_smooth _ _).sub (ramp_smooth _ _)

theorem one (ht : t ∈ W.active) : W.pulse t = 1 := by
  rw [pulse,Pi.sub_apply,ramp_right W.pos (by linarith [ht.1]),ramp_left W.positive ht.2,
    sub_zero]

theorem support : tsupport W.pulse ⊆ W.span := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  change W.pulse t ≠ 0 at ht
  constructor
  · by_contra! he
    have hl := he.le.trans ((sub_le_self _ W.pos.le).trans W.ordered)
    exact ht (by rw [pulse,Pi.sub_apply,ramp_left W.pos he.le,ramp_left W.positive hl,sub_self])
  by_contra! he
  exact ht (by rw [pulse,Pi.sub_apply,ramp_right W.pos (by linarith [W.ordered,W.positive]),
    ramp_right W.positive he.le,sub_self])

theorem estimate (d k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b σ : ℝ} (W : Window a b),
      0 < σ → σ ≤ 1 → σ ≤ W.left → σ ≤ W.right →
      ∀ p : SpaceTime d, JetBound k (W.pulse ∘ Prod.fst) p (C * σ⁻¹^k) := by
  obtain ⟨C,hC,hc⟩ := ramp_bound k
  refine ⟨C+C,by linarith,?_⟩
  intro a b σ W hσ hs hl hr p j hj
  let A := ContinuousLinearMap.fst ℝ ℝ (Point d)
  have ha : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun z => by rw [one_mul]; exact norm_fst_le z
  have hb : JetBound k W.pulse p.1 ((C+C) * σ⁻¹^k) := by
    rw [add_mul]
    exact (hc hσ hs hl _ _).sub (hc hσ hs hr _ _) (ramp_smooth _ _).contDiffAt
      (ramp_smooth _ _).contDiffAt
  change ‖iteratedFDeriv ℝ j (W.pulse ∘ A) p‖ ≤ _
  rw [A.iteratedFDeriv_comp_right W.smooth _ (by simp : (j : ℕ∞ω) ≤ ∞)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ha)).trans (hb j hj))

def shrinking (a : ℝ) (hσ : 0 < σ) (hs : σ ≤ h/12) : Window a (a+h) :=
  ⟨a+σ,a+7*h/8,σ/2,h/32,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem shrinking_span (a : ℝ) (hσ : 0 < σ) (hs : σ ≤ h/12) :
    (shrinking a hσ hs).span = Icc (a+σ/2) (a+29*h/32) := by
  simp only [span,shrinking]
  congr 1 <;> ring

end Window

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
  [Fintype (Index D z)]

namespace Patch

variable (S : Patch T z Γ) (W : Window a b)

def cutoff (p : SpaceTime d) := W.pulse p.1 * S.χ p.2

theorem cutoff_smooth : ContDiff ℝ ∞ (S.cutoff W) :=
  (W.smooth.comp contDiff_fst).mul (S.regular.comp contDiff_snd)

theorem cutoff_support : tsupport (S.cutoff W) ⊆ W.span ×ˢ tsupport S.χ := by
  apply closure_minimal _ (isClosed_Icc.prod (isClosed_tsupport _))
  intro p hp
  change W.pulse p.1 * S.χ p.2 ≠ 0 at hp
  exact ⟨W.support (subset_tsupport _ (left_ne_zero_of_mul hp)),
    subset_tsupport _ (right_ne_zero_of_mul hp)⟩

theorem cutoff_one {p : SpaceTime d} (hp : p ∈ W.active ×ˢ S.inner) :
    S.cutoff W p = 1 := by rw [cutoff,W.one hp.1,S.active hp.2,one_mul]

theorem cutoff_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b σ : ℝ} (W : Window a b),
      0 < σ → σ ≤ 1 → σ ≤ W.left → σ ≤ W.right →
      ∀ p ∈ tsupport (S.cutoff W), JetBound k (S.cutoff W) p (C * σ⁻¹^k) := by
  obtain ⟨A,hA,ha⟩ := Window.estimate d k
  obtain ⟨B,hB,hb⟩ := static_jets S.bounded S.regular k
  have h := zero_le_one.trans hA
  refine ⟨‖ContinuousLinearMap.mul ℝ ℝ‖ * (2^k * A * B),by positivity,?_⟩
  intro a b σ W hσ hs hl hr p hp
  refine (scalar_product_jets (W.smooth.comp contDiff_fst) (S.regular.comp contDiff_snd)
    (ha W hσ hs hl hr p) (hb p (S.cutoff_support W hp).2)).mono ?_
  exact le_of_eq (by ring)

end Patch
end NavierStokes.BoundaryDirection
