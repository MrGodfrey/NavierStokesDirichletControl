module

public import NavierStokes.Strong.Background
public import NavierStokes.Linear.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform control cost on the middle sixth of each interval -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open Observability

variable {n : ℕ} {D : Domain n} {G : Background n} {S W : Set (Point n)}
    {a b c l L κ M R K h p q : ℝ}

def middleCost (κ L M R K : ℝ) : ℝ :=
  |648 * cost κ L (Real.exp (M^2)) R| + K^2 + 1

theorem middle_cost (hh : h ∈ Ioc 0 1) :
    linearCost κ L M R (h/6) * Real.exp (K^2 * (a+h/3-a) / 2) ≤
      Real.exp (middleCost κ L M R K * (h^4)⁻¹) := by
  let X := 648 * cost κ L (Real.exp (M^2)) R
  have he : cost κ L (Real.exp (M^2)) R * ((h/6)^4)⁻¹ / 2 = X * (h^4)⁻¹ := by
    unfold X
    rw [div_pow,inv_div]
    ring
  have hl : 1 ≤ (h^4)⁻¹ := one_le_inv₀ (pow_pos hh.1 4) |>.mpr
    (pow_le_one₀ hh.1.le hh.2)
  rw [linearCost,he,← Real.exp_add,Real.exp_le_exp,middleCost]
  have hu := mul_le_mul_of_nonneg_right (le_abs_self X) (zero_le_one.trans hl)
  have hk := mul_le_mul_of_nonneg_left hl (sq_nonneg K)
  have ht := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg K)
  change X * _ + _ ≤ (|X| + K^2 + 1) * _
  linarith only [hu,hk,ht,hl,sq_nonneg K]

def Observes (D : Domain n) (G : Background n) (S : Set (Point n))
    (p q κ L R : ℝ) : Prop :=
  ∀ c l, p ≤ c → c+l ≤ q → l ∈ Ioc 0 1 →
    ∃ W : Set (Point n), ∃ F : D.SpatialWeight W,
      WeightedObservation D ((G.onSlab c l).backward D) F S κ L l R

set_option maxHeartbeats 600000

theorem Observes.supported [NeZero n]
    (hw : Observes D G S p q κ L R)
    (hS : MeasurableSet S) (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hR : 0 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a h, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 → ∀ x : D.VGraph,
      ∃ f, ∃ hs : Supported D G S a (a+h) (a+h/3) (h/6) x f,
        ‖hs.mem.toLp _‖ ≤ Real.exp (C * (h^4)⁻¹) * ‖D.massInclusion x‖ := by
  obtain ⟨M,_,hM⟩ := exists_drift_bound p q (G.backward_smooth D).continuous
  obtain ⟨K,_,hK⟩ := forward_bound G D p q
  refine ⟨middleCost κ L M R K,le_add_of_nonneg_left (by positivity),fun a h ha hb hh x => ?_⟩
  have hl : h/6 ∈ Ioc (0:ℝ) 1 := by constructor <;> linarith only [hh.1,hh.2]
  have hc : a ≤ a+h/3 := by linarith only [hh.1]
  have he : a+h/3+h/6 ≤ a+h := by linarith only [hh.1]
  obtain ⟨W,F,ho⟩ := hw _ _ (ha.trans hc) (he.trans hb) hl
  have hm (t : ℝ) (ht : t ∈ Icc 0 (h/6)) :
      ‖(G.onSlab (a+h/3) (h/6)).backward D t‖ ≤ M :=
    hM.bound (reflect 0 (h/6) t + (a+h/3)) (by
      unfold reflect
      constructor <;> linarith only [ht.1,ht.2,hc,ha,hb,he])
  have hk := fun t ht => hK.bound t (Icc_subset_Icc ha
    (show a+h/3 ≤ q by linarith only [hh.1,hb]) ht)
  obtain ⟨f,hs,hn⟩ := Supported.on_slab ho hS hκ hL hl hR hm hk hc he x
  refine ⟨f,hs,hn.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (middle_cost hh) (norm_nonneg _)

end NavierStokes.Linear
