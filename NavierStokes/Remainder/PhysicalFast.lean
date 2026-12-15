module

public import NavierStokes.Remainder.StrainWork
public import NavierStokes.Remainder.ForceBound
public import NavierStokes.Remainder.Conservative
public import NavierStokes.Remainder.FastExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform fast bounds for the physical drift and the physical residual -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


open Pressure

variable [NeZero d] {κ : ℝ} {L : NavierStokes.Force d} {hr : Continuous L}

theorem Rapid.fast (h : Rapid D G.slice hr a b δ M κ)
    (hg : ∀ t ∈ Icc a b, D.SmoothSolenoidal (G.slice t))
    (hH : 0 < H) (hh : D.Hardy H)
    (hκ : 0 ≤ κ) (hk : κ*H^2 ≤ 1/8) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hM : 0 ≤ M) (hc : 1+M ≤ C) (hc' : M*H ≤ C) (hd : driftFactor H M ≤ C) :
    ∃ P, FastBounds (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D)
      (-bodySlice D hr) P a b δ C := by
  obtain ⟨P,hp,hb,h₁⟩ := h.oscillation
  have hm : M ≤ C := by linarith only [hc]
  refine ⟨strainPath D hp,strainPath_ac hp a b,fun t ht => ?_,fun t ht => ?_,
    fun t ht z => ?_,fun t ht => ?_,fun t ht z => ?_⟩
  · exact (strain_bound (D := D) hM (Potential.slice (closure D.carrier) hp t)
      (hb t ht)).trans hm
  · obtain ⟨A,hA,ha⟩ := h₁ t ht
    obtain ⟨R,hR,he⟩ := strainPath_deriv (D := D) (δ := δ) (t := t) hp hA hM
      (fun x hx => (ha x hx).2.1)
    refine ⟨selfPart_symmetric _,R,strainOf D hA,hR.trans hm,?_,he,fun v => ?_⟩
    · exact (strain_bound (D := D) hM ⟨fun x => A x,hA.comp continuous_subtype_val⟩
        (fun x hx => (ha x hx).1)).trans hm
    · exact (strain_work (hg t (Ioo_subset_Icc_self ht)) hh hκ hk hA
        (δ := δ) (M := M) (fun x hx => (ha x hx).2.2) v).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))
  · exact (forward_bound (hg t (Ioo_subset_Icc_self ht)) hδ h1 hH hh
      (h.speed t ht) (h.gradient t ht) z).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  · rw [Pi.neg_apply,norm_neg]
    exact (h.source t ht).trans hm
  · rw [Pi.neg_apply,inner_neg_left,abs_neg]
    refine (force_bound hh hr (h.weighted t ht) z).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hc' (mul_nonneg hδ.le (norm_nonneg z))]

theorem tail_drift (hH : 0 < H) (hh : D.Hardy H)
    (hs : D.SmoothSolenoidal (G.slice t))
    (h : ∀ z ∈ D.carrier, L (t,z) = 0 ∧ ‖G.slice t z‖ ≤ M ∧
      D.wallDist z * ‖fderiv ℝ (G.slice t) z‖ ≤ M) (hr : Continuous L) :
    (-bodySlice D hr) t = 0 ∧ ∀ v, ‖G.forward D t v‖ ≤ driftFactor H M * ‖v‖ := by
  constructor
  · rw [Pi.neg_apply,neg_eq_zero]
    apply Lp.ext
    refine (bodySlice_ae D hr t).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (h x hx).1
  intro v
  have h₁ (z) (hm : z ∈ D.carrier) : 1 * ‖G.slice t z‖ ≤ M :=
    (one_mul _).le.trans (h z hm).2.1
  have h₂ (z) (hm : z ∈ D.carrier) :
      1 * D.wallDist z * ‖fderiv ℝ (G.slice t) z‖ ≤ M := by
    rw [one_mul]
    exact (h z hm).2.2
  simpa only [one_mul] using forward_bound hs zero_lt_one le_rfl hH hh h₁ h₂ v

end NavierStokes.Remainder
