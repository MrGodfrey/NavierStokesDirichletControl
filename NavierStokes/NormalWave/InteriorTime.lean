module

public import NavierStokes.NormalWave.InteriorTower
import Mathlib.Tactic.Positivity

/-!
# Neumann bounds for closed-cylinder data

Time derivatives commute with the Neumann solution. No cutoff seminorm occurs in these bounds.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain Strong MeasureTheory

variable {D : Domain d} {f : SpaceTime d → ℝ} {n k : ℕ} {B : ℝ}

theorem rate_interior (h : ContDiff ℝ ∞ f) (hb : OnClosure D (n+1) f B) :
    OnClosure D n (rate f) B :=
  fun z hz => jet_part h.contDiffAt (v := (1,0)) (by simp [Prod.norm_def]) (hb z hz)

variable [NeZero d]

theorem interior_time_estimate (D : Domain d) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ j : ℕ,
      ∀ {f : SpaceTime d → ℝ} (h : ContDiff ℝ ∞ f),
      ∀ {B : ℝ}, 0 ≤ B → OnClosure D (n+j) f B →
      ∀ {I : Set ℝ}, IsOpen I → ∀ {g : ℝ → List (Fin d) → D.Bulk ℝ},
      Tower D I g → (∀ t ∈ I, g t [] = (D.neumann (bulk D h t)).val.fst) →
      ∀ t ∈ I, ∀ l : List (Fin d), l.length ≤ k → JetBound j (fun s => g s l) t (C * B) := by
  obtain ⟨n,C,hC,hc⟩ := interior_tower_estimate D k
  refine ⟨n,C,hC,?_⟩
  intro j
  induction j with
  | zero =>
    intro f h B hB hb I ho g hg h₀ t ht l hl
    exact JetBound.zero (hc h hB hb t _ (hg.grad t ht) (h₀ t ht) l hl)
  | succ j ih =>
    intro f h B hB hb I ho g hg h₀ t ht l hl
    refine JetBound.succ (hc h hB (fun z hz => (hb z hz).lower (Nat.le_add_right ..))
      t _ (hg.grad t ht) (h₀ t ht) l hl) ?_
    exact ih (rate_smooth h) hB (rate_interior h hb) ho
      (hg.derivative ho) (derivative_identify h ho h₀) t ht l hl

theorem interior_solution_bound (D : Domain d) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {f : SpaceTime d → ℝ} (h : ContDiff ℝ ∞ f),
      ∀ {B : ℝ}, 0 ≤ B → OnClosure D n f B →
      ∀ {a b : ℝ}, ∀ p ∈ Ioo a b ×ˢ closure D.carrier, ∀ j ≤ k,
        ‖iteratedFDerivWithin ℝ j (solution D h) (Ioo a b ×ˢ closure D.carrier) p‖ ≤ C*B := by
  obtain ⟨C,hC,hc⟩ := joint_bound D
  obtain ⟨n,A,hA,ha⟩ := interior_time_estimate D (k+d)
  refine ⟨n+k,((d:ℝ)+1)^k * (C*A),by positivity,?_⟩
  intro f h B hB hb a b p hp j hj
  obtain ⟨g,hg,h₀⟩ := D.neumann_time_tower (a := a) (b := b) (g := Function.curry f)
    h.contDiffOn (fun t _ => bulk_ae D h t)
  have hh := ha k h hB hb isOpen_Ioo hg h₀ p.1 hp.1
  have he : EqOn (solution D h) (joint g []) (Ioo a b ×ˢ closure D.carrier) := by
    intro z hz
    rw [joint,h₀ z.1 hz.1]
    rfl
  rw [iteratedFDerivWithin_congr he hp]
  refine (hc [] j hg isOpen_Ioo hp (R := A*B) (fun l hl =>
    (hh l (by simp only [List.length_nil] at hl; omega)).lower hj)).trans ?_
  rw [mul_assoc _ (C*A),mul_assoc C]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hj) (by positivity)

theorem interior_solution_jet (D : Domain d) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {f : SpaceTime d → ℝ} (h : ContDiff ℝ ∞ f),
      ∀ {B : ℝ}, 0 ≤ B → OnClosure D n f B →
      ∀ {N : SpaceTime d → ℝ}, ContDiff ℝ ∞ N →
        EqOn (solution D h) N (univ ×ˢ closure D.carrier) → OnClosure D k N (C*B) := by
  obtain ⟨n,C,hC,he⟩ := interior_solution_bound D k
  refine ⟨n,C,hC,?_⟩
  intro f h B hB hb N hN hn z hz j hj
  let J := Ioo (z.1-1) (z.1+1)
  have hm : z ∈ J ×ˢ closure D.carrier :=
    ⟨⟨sub_lt_self _ one_pos,lt_add_one _⟩,hz⟩
  have hh := he h hB hb z hm j hj
  have hu : UniqueDiffOn ℝ (J ×ˢ closure D.carrier) :=
    isOpen_Ioo.uniqueDiffOn.prod D.uniqueDiffOn_closure
  rw [iteratedFDerivWithin_congr (hn.mono (prod_mono (subset_univ _) Subset.rfl)) hm,
    iteratedFDerivWithin_eq_iteratedFDeriv hu (hN.contDiffAt.of_le (by simp)) hm] at hh
  exact hh

end NavierStokes.NormalWave
