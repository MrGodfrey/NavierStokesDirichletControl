module

public import NavierStokes.NormalWave.NeumannSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity

/-!
# Uniform joint derivatives of the Neumann solution

Time differentiation commutes with the normalized Neumann solver as
a bounded linear map into the spatial form domain. The spatial tower
of each derivative is then determined by its zeroth entry.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain Strong MeasureTheory TopologicalSpace
open scoped Distributions

variable {D : Domain d} {f : SpaceTime d → ℝ} {K : Compacts (Point d)}
  {g : ℝ → List (Fin d) → D.Bulk ℝ} {n k : ℕ} {B t : ℝ}

def rate (f : SpaceTime d → ℝ) (z : SpaceTime d) := fderiv ℝ f z (1,0)

theorem rate_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rate f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem rate_support (f : SpaceTime d → ℝ) : tsupport (rate f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra he
  exact hz (by simp [rate,(notMem_tsupport_iff_eventuallyEq.mp he).fderiv_eq])

theorem rate_bound (h : ContDiff ℝ ∞ f) (hb : Bounded (n+1) f B) :
    Bounded n (rate f) B :=
  fun z => jet_part h.contDiffAt (v := (1,0)) (by simp [Prod.norm_def]) (hb z)

theorem bulk_smooth (D : Domain d) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (bulk D h) :=
  D.family_smooth (f := Function.curry f) h

theorem bulk_deriv (D : Domain d) (h : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (bulk D h) (bulk D (rate_smooth h) t) t := by
  have he : deriv (bulk D h) t = bulk D (rate_smooth h) t := by
    apply Lp.ext
    refine (D.family_deriv (f := Function.curry f) h t 1).trans
      ((EventuallyEq.of_eq ?_).trans (bulk_ae D (rate_smooth h) t).symm)
    funext x
    have ha := HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x)
    exact ((h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t ha).deriv
  exact he ▸ ((bulk_smooth D h).differentiable (by simp) t).hasDerivAt

variable [NeZero d] {I : Set ℝ}

theorem derivative_identify (h : ContDiff ℝ ∞ f) (ho : IsOpen I)
    (h₀ : ∀ t ∈ I, g t [] = (D.neumann (bulk D h t)).val.fst) :
    ∀ t ∈ I, Strong.dt g t [] = (D.neumann (bulk D (rate_smooth h) t)).val.fst := by
  intro t ht
  have hh := (D.scalarEmbed ∘L D.neumann).hasFDerivAt.comp_hasDerivAt t (bulk_deriv D h t)
  exact (hh.congr_of_eventuallyEq ((ho.eventually_mem ht).mono fun _ hs => h₀ _ hs)).deriv

theorem time_estimate (D : Domain d) (K : Compacts (Point d)) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ j : ℕ,
      ∀ {f : SpaceTime d → ℝ} (h : ContDiff ℝ ∞ f), tsupport f ⊆ univ ×ˢ K →
      ∀ {B : ℝ}, 0 ≤ B → Bounded (n+j) f B →
      ∀ {I : Set ℝ}, IsOpen I → ∀ {g : ℝ → List (Fin d) → D.Bulk ℝ},
      Tower D I g → (∀ t ∈ I, g t [] = (D.neumann (bulk D h t)).val.fst) →
      ∀ t ∈ I, ∀ l : List (Fin d), l.length ≤ k → JetBound j (fun s => g s l) t (C * B) := by
  obtain ⟨n,C,hC,hc⟩ := tower_estimate D K k
  refine ⟨n,C,hC,?_⟩
  intro j
  induction j with
  | zero =>
    intro f h hs B hB hb I ho g hg h₀ t ht l hl
    exact JetBound.zero (hc h hs hB hb t _ (hg.grad t ht) (h₀ t ht) l hl)
  | succ j ih =>
    intro f h hs B hB hb I ho g hg h₀ t ht l hl
    refine JetBound.succ (hc h hs hB (hb.lower (Nat.le_add_right ..))
      t _ (hg.grad t ht) (h₀ t ht) l hl) ?_
    exact ih (rate_smooth h) ((rate_support _).trans hs) hB (rate_bound h hb) ho
      (hg.derivative ho) (derivative_identify h ho h₀) t ht l hl

def solution (D : Domain d) (h : ContDiff ℝ ∞ f) (z : SpaceTime d) :=
  D.neumannPotential (bulk D h z.1) z.2

theorem solution_smooth (D : Domain d) (h : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (solution D h) (univ ×ˢ closure D.carrier) :=
  D.neumann_joint (g := Function.curry f) h.contDiffOn (bulk_ae D h)

theorem solution_bound (D : Domain d) (K : Compacts (Point d)) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {f : SpaceTime d → ℝ} (h : ContDiff ℝ ∞ f), tsupport f ⊆ univ ×ˢ K →
      ∀ {B : ℝ}, 0 ≤ B → Bounded n f B →
      ∀ {a b : ℝ}, ∀ p ∈ Ioo a b ×ˢ closure D.carrier, ∀ j ≤ k,
        ‖iteratedFDerivWithin ℝ j (solution D h) (Ioo a b ×ˢ closure D.carrier) p‖ ≤ C*B := by
  obtain ⟨C,hC,hc⟩ := joint_bound D
  obtain ⟨n,A,hA,ha⟩ := time_estimate D K (k+d)
  refine ⟨n+k,((d:ℝ)+1)^k * (C*A),by positivity,?_⟩
  intro f h hs B hB hb a b p hp j hj
  obtain ⟨g,hg,h₀⟩ := D.neumann_time_tower (a := a) (b := b) (g := Function.curry f)
    h.contDiffOn (fun t _ => bulk_ae D h t)
  have hh := ha k h hs hB hb isOpen_Ioo hg h₀ p.1 hp.1
  have he : EqOn (solution D h) (joint g []) (Ioo a b ×ˢ closure D.carrier) := by
    intro z hz
    rw [joint,h₀ z.1 hz.1]
    rfl
  rw [iteratedFDerivWithin_congr he hp]
  refine (hc [] j hg isOpen_Ioo hp (R := A*B) (fun l hl =>
    (hh l (by simp only [List.length_nil] at hl; omega)).lower hj)).trans ?_
  rw [mul_assoc _ (C*A),mul_assoc C]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hj) (by positivity)

end NavierStokes.NormalWave
