module

public import NavierStokes.Layers.QuantOrdered
public import NavierStokes.BoundaryDirection.Parity
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


open BoundaryDirection
open scoped Real

variable {f : Profile}

theorem radialTail_odd (hf : Cell f) (ho : OddPhase f) : OddPhase (radialTail f) := by
  have h : radialTail (-f) = BoundaryDirection.shift (radialTail f) := by
    apply (show Cell (-f) by change Cell (fun z θ => -f z θ); simpa using hf.scale (-1)).tail_unique (BoundaryDirection.shift_mem hf.radialTail_spec.1)
    intro z θ
    change dz (radialTail f) z (θ+π) = -(-f z θ)
    rw [hf.radialTail_spec.2,Pi.neg_apply,Pi.neg_apply,ho]
  rw [map_neg] at h
  exact fun z θ => congrFun (congrFun h.symm z) θ

theorem slowGrad_odd (hf : Cell f) (ho : OddPhase f) (A : Flow d) (δ z θ t : ℝ) (x : Point d) :
    T.slowGrad A f δ z (θ+π) t x = -T.slowGrad A f δ z θ t x := by
  have hh := radialTail_odd hf ho
  apply ContinuousLinearMap.ext; intro w
  simp only [add_apply,smul_apply,neg_apply,slowGrad,ho _ θ,hh _ θ,hh.dz_mem _ θ,neg_smul,smul_neg]
  abel

theorem slowHeat_odd (hf : Cell f) (ho : OddPhase f) (A : Flow d) (δ z θ t : ℝ) (x : Point d) :
    T.slowHeat A f δ z (θ+π) t x = -T.slowHeat A f δ z θ t x := by
  have hh := radialTail_odd hf ho
  simp only [slowHeat,ho _ θ,hh _ θ,hh.dz_mem _ θ,neg_smul,smul_neg]
  abel

theorem slowGrad_off (A : Flow d) (f : Profile) (δ z θ t : ℝ) {x : Point d} (hx : x ∉ T.core) :
    T.slowGrad A f δ z θ t x = 0 := by
  have hm : T.mainWeight (A t) =ᶠ[𝓝 x] fun _ => 0 := T.extend_vanish (T.mainJet_capped _) hx
  have ht : T.tailWeight (A t) =ᶠ[𝓝 x] fun _ => 0 := T.extend_vanish (T.tailJet_capped _) hx
  apply ContinuousLinearMap.ext; intro w
  simp [slowGrad,normalOp,hm.fderiv_eq,ht.fderiv_eq,ht.self_of_nhds]

theorem ambientHeat_off (h : ∀ t x, x ∉ T.core → A t x = 0)
    (t : ℝ) {x : Point d} (hx : x ∉ T.core) : ambientHeat A t x = 0 := by
  have hd (i : Fin d) : (fun y => fderiv ℝ (A t) y (axis i)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [T.core_compact.isClosed.isOpen_compl.eventually_mem hx] with y hy
    have he : A t =ᶠ[𝓝 y] fun _ => 0 :=
      (T.core_compact.isClosed.isOpen_compl.eventually_mem hy).mono fun w hw => h _ _ hw
    simp [he.fderiv_eq]
  unfold ambientHeat
  rw [show (fun s => A s x) = fun _ => 0 from funext fun s => h s _ hx,
    deriv_const',zero_sub,neg_eq_zero]
  exact Finset.sum_eq_zero fun i _ => by simp [(hd i).fderiv_eq]

theorem slowHeat_off (A : Flow d) (f : Profile) (δ z θ t : ℝ) {x : Point d} (hx : x ∉ T.core) :
    T.slowHeat A f δ z θ t x = 0 := by
  have hm := T.ambientHeat_off (A := fun r => T.mainWeight (A r))
    (fun _ _ hy => T.extend_zero (T.mainJet_capped _) hy) t hx
  have ht := T.ambientHeat_off (A := fun r => T.tailWeight (A r))
    (fun _ _ hy => T.extend_zero (T.tailJet_capped _) hy) t hx
  have he : T.tailWeight (A t) =ᶠ[𝓝 x] fun _ => 0 := T.extend_vanish (T.tailJet_capped _) hx
  simp [slowHeat,hm,ht,curvature,he.self_of_nhds,he.fderiv_eq]

end NavierStokes.Domain.TubeWidth
