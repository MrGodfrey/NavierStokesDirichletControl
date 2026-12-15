module

public import NavierStokes.Observability.AdjointPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Mass and first-order energy extracted from the conjugated target

The mass term uses only the smallest exponential in space. The
first-order energy retains the pointwise exponential and a factor
of the large time parameter, sufficient for drift absorption.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {M L l s r t : ℝ} {O : Domain d} {F : D.SpatialWeight O.carrier}
    {W : Set (Point d)}

theorem density_lower (hL : 8 ≤ L) (hr : 1 ≤ r) {v : ℝ} (hv : v ∈ Icc 0 1)
    (y g p z : ℝ) :
    Real.exp (-2*A L r 0) * r^3 * y^2 + r * (Real.exp (-2*A L r v) * (g^2+y^2)) ≤
      2 * density L (X L r v) (A L r v) y g p z := by
  have hr₀ := zero_lt_one.trans_le hr
  have hl : 1 ≤ L := by linarith
  have hx := (X_bounds hL hr₀.le hv).1
  have hw := hr₀.trans_le hx
  have hb : β L 0 ≤ β L v :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add_right hv.1 _) (by linarith))
  have ha : A L r v ≤ A L r 0 := mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hr₀.le
  have h₁ : r ≤ L^2 * X L r v :=
    hx.trans (le_mul_of_one_le_left hw.le (one_le_pow₀ hl))
  have h₂ : r^3 ≤ L^4 * X L r v ^ 3 :=
    (pow_le_pow_left₀ hr₀.le hx 3).trans
      (le_mul_of_one_le_left (pow_nonneg hw.le 3) (one_le_pow₀ hl))
  have h₃ : r ≤ L^4 * X L r v ^ 3 :=
    (show r ≤ r^3 by simpa using pow_le_pow_right₀ hr (by decide : 1 ≤ 3)).trans h₂
  have h₄ : Real.exp (-2*A L r 0) ≤ Real.exp (-2*A L r v) :=
    Real.exp_le_exp.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul h₄ h₂ (pow_nonneg hr₀.le _)
    (Real.exp_pos _).le) (sq_nonneg y)
  have hg := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ Real.exp (-2*A L r v) * g^2 by positivity)
  have hy := mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ Real.exp (-2*A L r v) * y^2 by positivity)
  unfold density
  linarith only [hm,hg,hy,show 0 ≤ Real.exp (-2*A L r v) * ((p^2 + z^2) / X L r v)
    by positivity,show 0 ≤ Real.exp (-2*A L r v) * L^2 * X L r v * g^2 by positivity]

namespace Slab

variable (S : Slab D M l) (A₀ : SpatialBounds F)

def component (i : Fin d) (t : ℝ) := S.u t i

def conj (η : Point d → ℝ) (L s : ℝ) (i : Fin d) :=
  conjugate (phase η L s l) (S.component i)

def gainAt (L s : ℝ) (i : Fin d) (t : ℝ) :=
  let v := S.conj F.f L s i
  A₀.target (v t) (dt v t) L s l t

def totalGain (L s t : ℝ) := ∑ i, ∫ x, S.gainAt A₀ L s i t x ∂D.bulk

def mass (L s t : ℝ) :=
  let r := q s l t
  Real.exp (-2*A L r 0) * r^3 * velocityObservation D univ (S.u t)

theorem gain_regular (L s : ℝ) (i : Fin d) :
    Regular (Ioo 0 l) (S.gainAt A₀ L s i) :=
  A₀.target_regular ((phase_regular F.smooth L s l).conjugate (S.velocity i)) L s

theorem component_lower (hL : A₀.threshold ≤ L) (hs : l^4+l^8 ≤ s)
    (ht : t ∈ Ioo 0 l) {x : Point d} (hx : x ∈ D.carrier) (i : Fin d) :
    let r := q s l t
    Real.exp (-2*A L r 0) * r^3 * (S.u t i x)^2 +
      r * (Real.exp (-2*A L r (F.f x)) * (‖gradient (S.u t i) x‖^2 + (S.u t i x)^2)) ≤
      2 * A₀.comparison * S.gainAt A₀ L s i t x := by
  have h := density_lower (A₀.threshold_large hL) (one_le_q hs ht)
    ⟨(F.pos x hx).le,F.upper x (subset_closure hx)⟩ (S.u t i x) ‖gradient (S.u t i) x‖
    (dt (S.component i) t x) (lap (S.u t i) x)
  rw [mul_assoc 2 A₀.comparison]
  exact h.trans (mul_le_mul_of_nonneg_left
    (A₀.original_le hL hs (S.velocity i) ht (subset_closure hx)) (by norm_num))

theorem total_lower (hL : A₀.threshold ≤ L) (hs : l^4+l^8 ≤ s) (ht : t ∈ Ioo 0 l) :
    S.mass L s t + q s l t * (S.sliceAt ht).jetMass F.f L (q s l t) ≤
      2 * A₀.comparison * S.totalGain A₀ L s t := by
  let r := q s l t
  have hi (i) : Integrable (fun x => S.u t i x ^ 2) D.bulk :=
    integrable_bulk D (((S.velocity i).slice ht).continuous.pow 2)
  have hv := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hj := (S.sliceAt ht).jetMass_integrable F.smooth L r
  have hg (i) := integrable_bulk D (((S.gain_regular A₀ L s i).slice ht).continuous)
  have hk := integrable_finsetSum Finset.univ (fun i _ => hg i)
  change Real.exp (-2*A L r 0) * r^3 * velocityObservation D univ (S.u t) +
    r * (S.sliceAt ht).jetMass F.f L r ≤ _
  rw [velocityObservation,Measure.restrict_univ,Slice.jetMass,totalGain,
    ← integral_finsetSum _ (fun i _ => hg i),← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add (hv.const_mul _) (hj.const_mul _)]
  refine integral_mono_ae ((hv.const_mul _).add (hj.const_mul _)) (hk.const_mul _) ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  simp only [velocityJet,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => S.component_lower A₀ hL hs ht hx i

end Slab

end NavierStokes.Observability.Heat
