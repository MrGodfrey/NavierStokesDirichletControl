module

public import NavierStokes.Linear.SupportWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Interior support from unweighted adjoint observation -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open Observability

variable {n : ℕ} {D : Domain n} {G : Background n} {S W : Set (Point n)}
    {a b c l L κ M R K h p q : ℝ}

def ObservableWindows (D : Domain n) (G : Background n) (S : Set (Point n))
    (p q κ L R : ℝ) (hS : MeasurableSet S) : Prop :=
  ∀ c l, p ≤ c → c+l ≤ q → l ∈ Ioc 0 1 →
    ∀ M, (∀ t ∈ Icc 0 l, ‖(G.onSlab c l).backward D t‖ ≤ M) →
      Observable (V := D.VGraph) (H := D.Velocity) (U := D.Velocity)
        D.massInclusion ((G.onSlab c l).backward D) (mask (E := Point n) D.bulk hS)
        0 l (linearCost κ L M R l)

set_option maxHeartbeats 600000

theorem Supported.on_observable_slab [NeZero n] {hS : MeasurableSet S}
    (hw : Observable (V := D.VGraph) (H := D.Velocity) (U := D.Velocity)
      D.massInclusion ((G.onSlab c l).backward D) (mask (E := Point n) D.bulk hS)
      0 l (linearCost κ L M R l))
    (hl : l ∈ Ioc 0 1)
    (hk : ∀ t ∈ Icc a c, ‖G.forward D t‖ ≤ K)
    (ha : a ≤ c) (hb : c+l ≤ b) (x : D.VGraph) :
    ∃ f, ∃ h : Supported D G S a b c l x f, ‖h.mem.toLp _‖ ≤
      linearCost κ L M R l * (Real.exp (K^2*(c-a)/2) * ‖D.massInclusion x‖) := by
  have hB := (G.forward_smooth D).continuous
  obtain ⟨u,r,hu⟩ := Linear.solve (i := D.massInclusion) D.massInclusion_compact
    D.massInclusion_injective hB.continuousOn MemLp.zero ha x
  have he : ‖D.massInclusion (u c)‖ ≤ Real.exp (K^2*(c-a)/2) * ‖D.massInclusion x‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    rw [mul_pow,← Real.exp_nat_mul,show (↑(2 : ℕ) : ℝ) * (K^2*(c-a)/2) = K^2*(c-a)
      by push_cast; ring]
    have hp := hu.mass_bound hk le_rfl ha le_rfl
    rwa [hu.strong.initial] at hp
  obtain ⟨f,hf,hcost,hspace,w,d,hs,hw'⟩ := interior_null_control hl.1.le hS
    ((G.shift c).forward_smooth D).continuous.continuousOn
    ((G.onSlab c l).backward_smooth D).continuous.continuousOn
    ((G.shift c).dual D 0 l) hw (Real.exp_pos _).le (u c)
  rw [Background.shift_forward] at hs
  have hk' := hs.translate c
  obtain ⟨hg,heq⟩ := translated_norm hf c
  obtain ⟨hpad,hpeq⟩ := padded_norm hg ha hb
  have hw0 : w (c+l-c) = 0 := by rwa [add_sub_cancel_left]
  have hsol := padded_solution D.massInclusion_compact D.massInclusion_injective
    hB.continuousOn ha (le_add_of_nonneg_right hl.1.le) hb hu hg hk' hw0
  refine ⟨_,⟨hpad,fun t ht => indicator_of_notMem ht _,?_,hsol⟩,?_⟩
  · intro t
    by_cases ht : t ∈ Ioo c (c+l)
    · rw [indicator_of_mem ht]
      exact hspace _
    · rw [indicator_of_notMem ht]
      filter_upwards [Lp.coeFn_zero (Point n) 2 D.bulk] with z hz _ using hz
  · exact hpeq.trans_le (heq.trans_le (hcost.trans
      (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)))

theorem ObservableWindows.supported [NeZero n] {hS : MeasurableSet S}
    (hw : ObservableWindows D G S p q κ L R hS) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a h, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 → ∀ x : D.VGraph,
      ∃ f, ∃ hs : Supported D G S a (a+h) (a+h/3) (h/6) x f,
        ‖hs.mem.toLp _‖ ≤ Real.exp (C * (h^4)⁻¹) * ‖D.massInclusion x‖ := by
  obtain ⟨M,_,hM⟩ := exists_drift_bound p q (G.backward_smooth D).continuous
  obtain ⟨K,_,hK⟩ := forward_bound G D p q
  refine ⟨middleCost κ L M R K,le_add_of_nonneg_left (by positivity),fun a h ha hb hh x => ?_⟩
  have hl : h/6 ∈ Ioc (0:ℝ) 1 := by constructor <;> linarith only [hh.1,hh.2]
  have hc : a ≤ a+h/3 := by linarith only [hh.1]
  have he : a+h/3+h/6 ≤ a+h := by linarith only [hh.1]
  have ho := hw _ _ (ha.trans hc) (he.trans hb) hl
  have hm (t : ℝ) (ht : t ∈ Icc 0 (h/6)) :
      ‖(G.onSlab (a+h/3) (h/6)).backward D t‖ ≤ M :=
    hM.bound (reflect 0 (h/6) t + (a+h/3)) (by
      unfold reflect
      constructor <;> linarith only [ht.1,ht.2,hc,ha,hb,he])
  have hk := fun t ht => hK.bound t (Icc_subset_Icc ha
    (show a+h/3 ≤ q by linarith only [hh.1,hb]) ht)
  obtain ⟨f,hs,hn⟩ := Supported.on_observable_slab (ho M hm) hl hk hc he x
  refine ⟨f,hs,hn.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (middle_cost hh) (norm_nonneg _)

end NavierStokes.Linear
