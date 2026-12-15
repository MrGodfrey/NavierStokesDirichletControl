module

public import NavierStokes.BoundaryDirection.Batch
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform data for the boundary layers

The error is extended in space-time, so a solenoidal lifting can be
applied directly. Under a common scaling of the normal modes the
extension and the matching tangent datum both scale quadratically. -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Linear NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
  [Fintype (Index D z)] {S : Patch T z Γ} {a b : ℝ} {W : Window a b}
  {G : SpaceTime d → Point d} {k : ℕ} {B ε : ℝ}

structure Family (S : Patch T z Γ) (W : Window a b)
    (G : SpaceTime d → Point d) (k : ℕ) (B ε : ℝ) where
  driver : Band D z → Driver D W.span (tsupport S.χ)
  error : SpaceTime d → Point d
  smooth : ContDiff ℝ ∞ error
  off : ∀ t ∉ W.span, ∀ x ∈ closure D.carrier, error (t,x) = 0
  bound : ∀ i, (driver i).Bound k B
  small : OnClosure D k error ε
  wall : ∀ t ∈ Icc a b, ∀ x ∈ frontier D.carrier,
    average bandTone (fun i => (driver i).layer t x) (fun i => (driver i).F (t,x)) =
      project (D.normal x) (G (t,x)) + error (t,x)

def Batch.toFamily {R C : Mode D z → ℝ} (H : Batch S W G k R C)
    (hG : S.Localized W G) (hR : ∀ m, R m ≤ B) {E : ℝ} (hC : ∀ m, C m ≤ E)
    (hE : Fintype.card (Mode D z) * E ≤ ε) : Family S W G k B ε where
  driver := H.driver
  error := H.error
  smooth := H.smooth
  off := H.error_off
  bound i := ⟨fun _ => ((H.driver_bound i).1 _).mono (hR _),
    fun _ hx => ((H.driver_bound i).2 _ hx).mono (hR _)⟩
  small _ hx := (H.error_bound hC _ hx).mono hE
  wall _ ht _ hx := H.wall hG ht hx

namespace Family

variable (H : Family S W G k B ε)

def scale {r : ℝ} (hr : 0 ≤ r) :
    Family S W (r • G) k (Real.sqrt r * B) (r * ε) where
  driver i := (H.driver i).scale (Real.sqrt r)
  error := r • H.error
  smooth := (contDiff_const (c := r)).smul H.smooth
  off t ht x hx := by rw [Pi.smul_apply,H.off t ht x hx,smul_zero]
  bound i := by
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg r)] using
      (H.driver i).scale_bound (H.bound i) (Real.sqrt r)
  small p hx := by
    have h := jet_scale H.smooth.contDiffAt (H.small p hx) r
    rw [Real.norm_of_nonneg hr] at h
    exact h
  wall t ht x hx := by
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,← smul_add,← H.wall t ht x hx]
    unfold average
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [Driver.scale_layer]
    simp only [Driver.scale,smul_smul]
    congr 1
    linear_combination (bandTone i).mean (bandTone j) * (H.driver j).F (t,x) *
      Real.sq_sqrt hr

def normalize {r : ℝ} (hr : 0 < r) (A : Family S W (r⁻¹ • G) k B ε) :
    Family S W G k (Real.sqrt r * B) (r * ε) := by
  have H := A.scale hr.le
  rwa [smul_inv_smul₀ hr.ne'] at H

theorem tangent {t : ℝ} (ht : t ∈ Icc a b) {x : Point d} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,H.error (t,x)⟫ = 0 := by
  have hs : ⟪D.normal x,project (D.normal x) (G (t,x))⟫ = 0 := by
    rw [project_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      D.normal_unit hx,one_pow,mul_one,sub_self]
  have he := congrArg (fun y => ⟪D.normal x,y⟫) (H.wall t ht x hx)
  simp only [average,inner_sum,real_inner_smul_right,fun i => (H.driver i).tangent t hx,
    mul_zero,Finset.sum_const_zero,inner_add_right,hs,zero_add] at he
  exact he.symm

end Family
end NavierStokes.BoundaryDirection
