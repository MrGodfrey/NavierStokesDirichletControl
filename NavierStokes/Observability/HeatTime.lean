module

public import NavierStokes.Observability.HeatFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Space-time integration of the conjugated heat equation

On each compact subinterval of the open cylinder the full energy
difference is retained. The time derivative of a homogeneous boundary
value is derived from the zero trace itself.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {I : Set ℝ} {r s t : ℝ} {u v a V h : ℝ → Point d → ℝ}

namespace Regular

theorem const (ho : IsOpen I) (b : ℝ) : Regular I (fun _ (_ : Point d) => b) :=
  ⟨ho,fun _ _ _ => contDiffAt_const⟩

theorem add (hu : Regular I u) (hv : Regular I v) :
    Regular I (fun t x => u t x + v t x) :=
  ⟨hu.isOpen,fun t ht x => (hu.smooth t ht x).add (hv.smooth t ht x)⟩

theorem sub (hu : Regular I u) (hv : Regular I v) :
    Regular I (fun t x => u t x - v t x) :=
  ⟨hu.isOpen,fun t ht x => (hu.smooth t ht x).sub (hv.smooth t ht x)⟩

theorem mul (hu : Regular I u) (hv : Regular I v) :
    Regular I (fun t x => u t x * v t x) :=
  ⟨hu.isOpen,fun t ht x => (hu.smooth t ht x).mul (hv.smooth t ht x)⟩

theorem pow (hu : Regular I u) (n : ℕ) : Regular I (fun t x => u t x ^ n) :=
  ⟨hu.isOpen,fun t ht x => (hu.smooth t ht x).pow n⟩

theorem neg (hu : Regular I u) : Regular I (fun t x => -u t x) :=
  ⟨hu.isOpen,fun t ht x => (hu.smooth t ht x).neg⟩

theorem div_const (hu : Regular I u) (b : ℝ) : Regular I (fun t x => u t x / b) := by
  simp_rw [div_eq_mul_inv]
  exact hu.mul (const hu.isOpen _)

theorem plus (hu : Regular I u) (hV : Regular I V) :
    Regular I (fun t => Heat.plus (u t) (V t)) :=
  hu.laplacian.neg.add (hV.mul hu)

theorem minus (hu : Regular I u) (ha : Regular I a) :
    Regular I (fun t => Heat.minus (u t) (dt u t) (a t)) :=
  (hu.time_smooth.sub ((const hu.isOpen 2).mul (hu.dot ha))).sub (ha.laplacian.mul hu)

theorem op (hu : Regular I u) (ha : Regular I a) (hV : Regular I V) :
    Regular I (fun t => Heat.op (u t) (dt u t) (a t) (V t)) :=
  (hu.plus hV).add (hu.minus ha)

theorem change (hu : Regular I u) (hV : Regular I V) :
    Regular I (fun t => changeEnergy (u t) (dt u t) (V t) (dt V t)) :=
  (((const hu.isOpen 2).mul (hu.time_smooth.dot hu)).add
    (hV.time_smooth.mul (hu.pow 2))).add
      ((((const hu.isOpen 2).mul hV).mul hu).mul hu.time_smooth)

theorem gain (hu : Regular I u) (ha : Regular I a) (hV : Regular I V) (hh : Regular I h) :
    Regular I (fun t => Heat.gain (u t) (dt u t) (a t) (V t) (h t) (dt V t)) := by
  have k : Regular I (fun _ (_ : Point d) => (2 : ℝ)) := const hu.isOpen _
  have M := hh.add ha.laplacian
  have H := ((const hu.isOpen (-4)).mul (ha.hess_grad hu)).add ((k.mul M).mul (hu.dot hu))
  have B := (((k.mul (hV.dot ha)).sub hh.laplacian).add ((k.mul M).mul hV)).sub hV.time_smooth
  exact ((H.add (B.mul (hu.pow 2))).sub ((k.mul (M.pow 2)).mul (hu.pow 2))).add
    ((((hu.plus hV).pow 2).add ((hu.minus ha).pow 2)).div_const 2)

theorem dt_zero (hu : Regular I u) (hz : ∀ s ∈ I, ∀ x ∈ frontier D.carrier, u s x = 0)
    (ht : t ∈ I) (x : Point d) (hx : x ∈ frontier D.carrier) : dt u t x = 0 := by
  have he : (fun s => u s x) =ᶠ[𝓝 t] fun _ => 0 :=
    eventually_of_mem (hu.isOpen.mem_nhds ht) fun s hs => hz s hs x hx
  exact (hu.time ht x).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem energy_deriv (hu : Regular I u) (hV : Regular I V) (ht : t ∈ I) (x : Point d) :
    HasDerivAt (fun s => energy (u s) (V s) x)
      (changeEnergy (u t) (dt u t) (V t) (dt V t) x) t := by
  have hg := hu.grad.time ht x
  rw [hu.grad_dt ht x] at hg
  have hh := (hg.inner ℝ hg).add ((hV.time ht x).mul ((hu.time ht x).pow 2))
  convert hh using 1
  · rfl
  unfold changeEnergy Heat.dot
  rw [real_inner_comm (gradient (u t) x)]
  norm_num
  ring

end Regular

/-- Exact time integration of the energy derivative. -/
theorem change_integral (D : Domain d) (hu : Regular I u) (hV : Regular I V)
    (hrs : r ≤ s) (hI : Icc r s ⊆ I) :
    (∫ t in Ioc r s, ∫ x, changeEnergy (u t) (dt u t) (V t) (dt V t) x ∂D.bulk) =
      (∫ x, energy (u s) (V s) x ∂D.bulk) - ∫ x, energy (u r) (V r) x ∂D.bulk := by
  let B := fun t => changeEnergy (u t) (dt u t) (V t) (dt V t)
  have hb : Regular I B := hu.change hV
  have he (t) (ht : t ∈ Icc r s) := integrable_bulk D
    (energy_smooth (hu.slice (hI ht)) (hV.slice (hI ht))).continuous
  have hswap := integral_integral_swap (hb.integrable D hI)
  rw [← integral_sub (he s (right_mem_Icc.mpr hrs)) (he r (left_mem_Icc.mpr hrs))]
  refine hswap.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  have hc : ContinuousOn (fun t => B t x) (uIcc r s) := by
    rw [uIcc_of_le hrs]
    intro t ht
    exact (hb.time (hI ht) x).continuousAt.continuousWithinAt
  dsimp only
  rw [← intervalIntegral.integral_of_le hrs]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => energy (u t) (V t) x) _ hc.intervalIntegrable
  rw [uIcc_of_le hrs]
  exact fun t ht => hu.energy_deriv hV (hI ht) x

/-- Integrated Carleman identity with the normal flux dropped and the
endpoint energy difference displayed. -/
theorem gain_spacetime [NeZero d] (hu : Regular I u) (ha : Regular I a)
    (hV : Regular I V) (hh : Regular I h) (hrs : r ≤ s) (hI : Icc r s ⊆ I)
    (hz : ∀ t ∈ I, ∀ x ∈ frontier D.carrier, u t x = 0)
    (hn : ∀ t ∈ I, ∀ x ∈ frontier D.carrier, 0 ≤ fderiv ℝ (a t) x (D.normal x)) :
    (∫ t in Ioc r s, ∫ x, gain (u t) (dt u t) (a t) (V t) (h t) (dt V t) x ∂D.bulk) +
      ((∫ x, energy (u s) (V s) x ∂D.bulk) - ∫ x, energy (u r) (V r) x ∂D.bulk) ≤
      ∫ t in Ioc r s, ∫ x, op (u t) (dt u t) (a t) (V t) x ^ 2 ∂D.bulk := by
  have h₁ := (hu.gain ha hV hh).integrable_mass D hI
  have h₂ := (hu.change hV).integrable_mass D hI
  have h₃ := ((hu.op ha hV).pow 2).integrable_mass D hI
  rw [← change_integral D hu hV hrs hI,← integral_add h₁ h₂]
  apply integral_mono_ae (h₁.add h₂) h₃
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hi := hI (Ioc_subset_Icc_self ht)
  exact gain_integral (hu.slice hi) (hu.time_smooth.slice hi) (ha.slice hi) (hV.slice hi)
    (hh.slice hi) (hV.time_smooth.slice hi).continuous (hz t hi) (hu.dt_zero hz hi) (hn t hi)

end NavierStokes.Observability.Heat
