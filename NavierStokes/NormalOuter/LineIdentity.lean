module

public import NavierStokes.NormalOuter.LineMatch
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact operation of the physical heat and transport terms on a packet -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


theorem zeroth_eq (T : D.TubeWidth) (hu : ContDiff ℝ ∞ U) (hf : ContDiff ℝ ∞ F)
    (t : ℝ) (hx : x ∈ D.carrier) :
    zeroth U F (t,x) = ambientHeat (sectionAt F) t x +
      (fderiv ℝ (sectionAt U t) x (F (t,x)) + fderiv ℝ (sectionAt F t) x (U (t,x))) := by
  have hd : HasDerivAt (fun u => F (u,x)) (fderiv ℝ F (t,x) (1,0)) t :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  rw [← T.thermal_ambient _ t hx,TubeWidth.thermal,NormalOuter.lap_at hf t hx,
    NormalOuter.space_at hu,NormalOuter.space_at hf]
  exact congrArg (fun z => z - NormalOuter.lap F (t,x) + NormalOuter.mix U F (t,x))
    hd.deriv.symm

open ContinuousLinearMap in
set_option maxHeartbeats 600000 in
theorem core_identity (hu : ContDiff ℝ ∞ U) (hf : ContDiff ℝ ∞ F)
    (hc : Cell f) (hg : ContDiff ℝ ∞ (front T F)) (hh : ContDiff ℝ ∞ (back T F))
    (s : T.Sample univ) (hpack : ContDiff ℝ ∞ (packet T F f s.δ)) :
    NormalOuter.run s.δ (orders T s.δ f U F) (s.t,s.x) =
      T.thermal (sectionAt (packet T F f s.δ)) s.t s.x +
        NormalOuter.mix U (packet T F f s.δ) (s.t,s.x) := by
  have hm := T.moving_heat_eq (A := sectionAt F) hf hc s
  have ha := T.quant_moving_gradient (A := sectionAt F) hf hc s (U (s.t,s.x))
  change T.thermal (sectionAt (packet T F f s.δ)) s.t s.x - _ = _ at hm
  change fderiv ℝ (sectionAt (packet T F f s.δ) s.t) s.x _ = _ at ha
  rw [eq_add_of_sub_eq hm,NormalOuter.mix,Pi.add_apply,NormalOuter.adv,NormalOuter.adv,
    ← NormalOuter.space_at hu,← NormalOuter.space_at hpack,ha]
  have hv : packet T F f s.δ (s.t,s.x) = f s.z s.angle • front T F (s.t,s.x) +
      s.δ • (radialTail f s.z s.angle • back T F (s.t,s.x)) := rfl
  rw [hv,map_add,map_smul,map_smul,map_smul]
  simp only [NormalOuter.run,orders,order₂,order₁,order₀,radial,Pi.smul_apply,Pi.add_apply,
    zeroth_eq T hu hg s.t s.inside,zeroth_eq T hu hh s.t s.inside,
    first,normalOp,slowGrad,slowHeat,add_apply,smul_apply,smulRight_apply,innerSL_apply_apply,
    (T.director_eq s.core).self_of_nhds]
  have he : sectionAt (front T F) = fun r => T.mainWeight (sectionAt F r) := rfl
  have hi : sectionAt (back T F) = fun r => T.tailWeight (sectionAt F r) := rfl
  simp only [he,hi,front,back,bend,Sample.angle,Sample.z]
  module

end NavierStokes.BoundaryDirection.NormalLine
