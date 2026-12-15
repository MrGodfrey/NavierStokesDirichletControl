module

public import NavierStokes.Layers.QuantDecay
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


theorem thermal_bound (ha : ContDiff ℝ ∞ A.uncurry)
    (hb : OnClosure D 2 A.uncurry B) (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    ‖T.thermal A t x‖ ≤ (1 + d : ℝ) * B := by
  have hj := hb (t,x) (subset_closure hx)
  have ht : HasDerivAt (fun s => A s x) (fderiv ℝ A.uncurry (t,x) (1,0)) t :=
    ((ha.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt (f := fun r => (r,x)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
  rw [thermal,D.vectorLaplace_eq _ hx,ht.deriv,add_mul,one_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add (jet_part ha.contDiffAt (v := (1,0)) (by simp [Prod.norm_def]) hj).base ?_
  apply (norm_sum_le _ _).trans
  have h (i : Fin d) : ‖fderiv ℝ (fun y => fderiv ℝ (A t) y (axis i)) x (axis i)‖ ≤ B := by
    let U : Flow d := fun s y => fderiv ℝ (A s) y (axis i)
    have hu : ContDiff ℝ ∞ U.uncurry := (spatial_smooth ha).clm_apply contDiff_const
    have he : U.uncurry = fun z => fderiv ℝ A.uncurry z (0,axis i) :=
      funext fun z => space_differential ha z _
    have hi : JetBound 1 U.uncurry (t,x) B := by
      rw [he]
      exact jet_part ha.contDiffAt (by simp [Prod.norm_def,axis]) hj
    change ‖fderiv ℝ (U t) x (axis i)‖ ≤ _
    rw [space_differential hu (t,x)]
    exact (jet_part hu.contDiffAt (v := (0,axis i)) (by simp [Prod.norm_def,axis]) hi).base
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

variable {f : Profile}

theorem scaled_quant (hf : Cell f) :
    T.QuantDecay 2 (fun A s => s.δ • T.thermal (T.running s.δ A f) s.t s.x -
      (heat f s.z s.angle * s.δ⁻¹) • A s.t s.x) := by
  obtain ⟨C,hC,h⟩ := T.curvature_core_bound 0
  have hk : T.QuantDecay 2 (fun A s => dz f s.z s.angle • T.curvature (A s.t) s.x) := by
    apply QuantDecay.times (Decays.profile hf.dz_mem) hC
    intro A B ha hB hb s
    exact (h ha (B := B) (fun z hz => (hb z hz).lower (by decide))
      (s.t,s.x) (subset_closure s.inside) s.core).base
  have ht : T.QuantDecay 2 (fun A s => f s.z s.angle • T.thermal A s.t s.x) := by
    apply QuantDecay.times (Decays.profile hf) (show 0 ≤ (1+d : ℝ) by positivity)
    intro A B ha hB hb s
    exact T.thermal_bound ha hb s.t s.inside
  apply (ht.delta.sub hk).congr
  intro A hA s
  rw [T.running_heat s.tube s.inside hA hf]
  change _ = s.δ • ((heat f s.z s.angle * s.δ⁻¹^2) • A s.t s.x -
      (dz f s.z s.angle * s.δ⁻¹) • T.curvature (A s.t) s.x +
      f s.z s.angle • T.thermal A s.t s.x) - _
  simp only [smul_add,smul_sub,smul_smul]
  rw [
    show s.δ * (heat f s.z s.angle * s.δ⁻¹ ^ 2) = heat f s.z s.angle * s.δ⁻¹ by
      have := s.pos; field_simp,
    show s.δ * (dz f s.z s.angle * s.δ⁻¹) = dz f s.z s.angle by
      have := s.pos; field_simp]
  abel

end NavierStokes.Domain.TubeWidth
