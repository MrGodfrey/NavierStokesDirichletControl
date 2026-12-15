module

public import NavierStokes.Linear.Restriction
public import NavierStokes.Linear.Mass
public import NavierStokes.Observability.RemoveWeights
public import NavierStokes.Spaces.Rellich
public import NavierStokes.Energy.PhysicalStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a weighted observation on a subregion to a supported control

This isolates the still required weighted Carleman inequality. It
includes the energy propagation, the reversed-time duality argument
and the support and norm of the realized distributed control.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

open Linear Observability

variable {d : ℕ} {D : Domain d} {S W : Set (Point d)}
    {a b l L κ M K R : ℝ} {B C : ℝ → HilbertMap D.VGraph D.Velocity}

def WeightedObservation (D : Domain d) (C : ℝ → HilbertMap D.VGraph D.Velocity)
    (F : D.SpatialWeight W) (S : Set (Point d)) (κ L l R : ℝ) : Prop :=
  ∀ y u e, Linear.Solution (V := ↥D.VGraph) (H := ↥D.Velocity) D.massInclusion C 0 l y 0 u e →
    (∫ t in Ioc 0 l, state F κ L l t (D.massInclusion (u t))) ≤
      R * ∫ t in Ioc 0 l, observed F S κ L l t (D.massInclusion (u t))

def linearCost (κ L M R l : ℝ) : ℝ :=
  Real.exp (cost κ L (Real.exp (M^2)) R * (l^4)⁻¹ / 2)

theorem WeightedObservation.observable {F : D.SpatialWeight W}
    (hw : WeightedObservation D C F S κ L l R) (hS : MeasurableSet S)
    (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hl : l ∈ Ioc 0 1) (hR : 0 ≤ R)
    (hm : ∀ t ∈ Icc 0 l, ‖C t‖ ≤ M) :
    Observable (V := ↥D.VGraph) (H := ↥D.Velocity) (U := ↥D.Velocity) D.massInclusion C (mask (E := Point d) D.bulk hS) 0 l (linearCost κ L M R l) := by
  intro y u e hu
  have hc := D.massInclusion.continuous.comp_continuousOn hu.strong.continuous
  have he (t : ℝ) (ht : t ∈ Icc (l/3) (2*l/3)) :
      ‖D.massInclusion (u l)‖^2 ≤ Real.exp (M^2) * ‖D.massInclusion (u t)‖^2 := by
    have ht' : t ∈ Icc 0 l := by constructor <;> linarith only [hl.1,ht.1,ht.2]
    refine (hu.mass_bound hm ht'.1 ht'.2 le_rfl).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (sq_nonneg _) hl.2)
  have h := remove_weights F hS hκ hL hl hc (Real.exp_pos (M^2)).le he hR (hw y u e hu)
  simp only [mask_norm,linearCost,sq (Real.exp _),← Real.exp_add,add_halves]
  exact h

private theorem supported {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure (Point d)} {j : V →L[ℝ] Lp E 2 μ}
    {A T : ℝ → V →L[ℝ] Lp E 2 μ}
    (hc : IsCompactOperator j) (hi : Function.Injective j)
    (hab : a ≤ b) (hS : MeasurableSet S)
    (hB : ContinuousOn A (Icc a b)) (hC : ContinuousOn T (Icc a b))
    (hdual : Dual j a b A T)
    (hobs : Observable j T (mask (E := E) μ hS) a b K) (hK : 0 ≤ K) (x : V) :
    ∃ f : ℝ → Lp E 2 μ, ∃ hf : MemLp f 2 (timeMeasure a b),
      ‖hf.toLp _‖ ≤ K * ‖j x‖ ∧
      (∀ t, ∀ᵐ z ∂μ, z ∉ S → f t z = 0) ∧
      ∃ w d, Linear.Solution j A a b x f w d ∧ w b = 0 := by
  obtain ⟨g,hg,w,d,hw,hz⟩ := null_control (V := V) (H := Lp E 2 μ) (U := Lp E 2 μ)
    (i := j) (P := mask (E := E) μ hS) hc hi hab hB hC hdual hobs hK x
  rw [mask_adjoint] at hw
  have hf := (Lp.memLp g).continuousLinearMap_comp (mask (E := E) μ hS)
  refine ⟨_,hf,le_trans ?_ hg,?_,w,d,hw,hz⟩
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
    exact mask_bound hS (g t)
  · intro t
    filter_upwards [mask_ae hS (g t)] with z hz hm
    exact hz.trans (indicator_of_notMem hm _)

set_option maxHeartbeats 300000 in
theorem interior_null_control (hab : a ≤ b) (hS : MeasurableSet S)
    (hB : ContinuousOn B (Icc a b)) (hC : ContinuousOn C (Icc a b))
    (hdual : Dual (V := ↥D.VGraph) (H := ↥D.Velocity) D.massInclusion a b B C)
    (hobs : Observable (V := ↥D.VGraph) (H := ↥D.Velocity) (U := ↥D.Velocity) D.massInclusion C (mask (E := Point d) D.bulk hS) a b K) (hK : 0 ≤ K) (x : D.VGraph) :
    ∃ f : ℝ → D.Velocity, ∃ hf : MemLp f 2 (timeMeasure a b),
      ‖hf.toLp _‖ ≤ K * ‖D.massInclusion x‖ ∧
      (∀ t, ∀ᵐ z ∂D.bulk, z ∉ S → f t z = 0) ∧
      ∃ w d, Linear.Solution (V := ↥D.VGraph) (H := ↥D.Velocity) D.massInclusion B a b x f w d ∧ w b = 0 :=
  supported (V := ↥D.VGraph) (E := Point d) (μ := D.bulk)
    (j := D.massInclusion) (A := B) (T := C) D.massInclusion_compact D.massInclusion_injective
    hab hS hB hC hdual hobs hK x

theorem WeightedObservation.control {F : D.SpatialWeight W}
    (hw : WeightedObservation D C F S κ L l R) (hS : MeasurableSet S)
    (hκ : 1 ≤ κ) (hL : 8 ≤ L) (hl : l ∈ Ioc 0 1) (hR : 0 ≤ R)
    (hm : ∀ t ∈ Icc 0 l, ‖C t‖ ≤ M)
    (hB : ContinuousOn B (Icc 0 l)) (hC : ContinuousOn C (Icc 0 l))
    (hdual : Dual (V := ↥D.VGraph) (H := ↥D.Velocity) D.massInclusion 0 l B C) (x : D.VGraph) :
    ∃ f : ℝ → D.Velocity, ∃ hf : MemLp f 2 (timeMeasure 0 l),
      ‖hf.toLp _‖ ≤ linearCost κ L M R l * ‖D.massInclusion x‖ ∧
      (∀ t, ∀ᵐ z ∂D.bulk, z ∉ S → f t z = 0) ∧
      ∃ w d, Linear.Solution (V := ↥D.VGraph) (H := ↥D.Velocity) D.massInclusion B 0 l x f w d ∧ w l = 0 :=
  interior_null_control hl.1.le hS hB hC hdual (hw.observable hS hκ hL hl hR hm)
    (Real.exp_pos _).le x

end NavierStokes.Domain
