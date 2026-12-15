module

public import NavierStokes.Linear.SupportTime
public import NavierStokes.Linear.WeightedGoal
import Mathlib.Tactic.Linarith

/-! # A null control on an interior time slab of the original time axis -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes


variable {n : ℕ} {D : Domain n} {G : Background n} {S W : Set (Point n)}
    {a b c l L κ M R K : ℝ} {x : D.VGraph}

theorem Background.shift_forward (G : Background n) (D : Domain n) (c : ℝ) :
    (G.shift c).forward D = fun t => G.forward D (t+c) := rfl

structure Supported (D : Domain n) (G : Background n) (S : Set (Point n))
    (a b c l : ℝ) (x : D.VGraph) (f : ℝ → D.Velocity) : Prop where
  mem : MemLp f 2 (timeMeasure a b)
  time : ∀ t ∉ Ioo c (c+l), f t = 0
  space : ∀ t, ∀ᵐ z ∂D.bulk, z ∉ S → f t z = 0
  solve : ∃ w d, Solution (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D)
    a b x f w d ∧ EqOn w 0 (Icc (c+l) b)

set_option maxHeartbeats 600000

theorem Supported.on_slab [NeZero n] {F : D.SpatialWeight W}
    (hw : WeightedObservation D ((G.onSlab c l).backward D) F S κ L l R)
    (hS : MeasurableSet S) (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hl : l ∈ Ioc 0 1) (hR : 0 ≤ R)
    (hm : ∀ t ∈ Icc 0 l, ‖(G.onSlab c l).backward D t‖ ≤ M)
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
  obtain ⟨f,hf,hcost,hspace,w,d,hs,hw'⟩ := hw.control hS hκ hL hl hR hm
    ((G.shift c).forward_smooth D).continuous.continuousOn
    ((G.onSlab c l).backward_smooth D).continuous.continuousOn
    ((G.shift c).dual D 0 l) (u c)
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

end NavierStokes.Linear
