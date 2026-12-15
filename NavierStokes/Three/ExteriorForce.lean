module

public import NavierStokes.Three.Exterior
public import NavierStokes.Stress.LinePhysical
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth) (δ : ℝ) (i : ι)

def primary (M : Exterior D Q ι) (j : ι × Bool) :=
  D.carrier.indicator (Domain.meanForce (D.waveVelocity (axis 2) (M.H j)))

def mean : Point 3 → Point 3 :=
  M.primary (i,false) + M.primary (i,true) + δ • (M.mode i).force T (M.n i)

theorem primary_spec (j : ι × Bool) :
    ContDiff ℝ ∞ (M.primary j) ∧ HasCompactSupport (M.primary j) ∧ tsupport (M.primary j) ⊆ Q := by
  obtain ⟨hs,hc,hu⟩ := D.waveForce_compact (axis 2) (M.H j)
  exact ⟨hs,hc,hu.trans (M.support j)⟩

theorem mean_spec :
    ContDiff ℝ ∞ (M.mean T δ i) ∧ HasCompactSupport (M.mean T δ i) ∧
      tsupport (M.mean T δ i) ⊆ Q := by
  obtain ⟨ha,ha',ha''⟩ := M.primary_spec (i,false)
  obtain ⟨hb,hb',hb''⟩ := M.primary_spec (i,true)
  obtain ⟨hc,hc',hc''⟩ := (M.mode i).force_spec T (M.n i)
  exact ⟨(ha.add hb).add (hc.const_smul δ),(ha'.add hb').add
    (hc'.smul_left (f := fun _ => δ)),(tsupport_add _ _).trans
      (union_subset ((tsupport_add _ _).trans (union_subset ha'' hb''))
        ((tsupport_smul_subset_right (fun _ => δ) _).trans hc''))⟩

theorem mean_eq {x : Point 3} (hx : x ∈ D.carrier) :
    M.mean T δ i x = (∑ j : Bool, Domain.meanForce (M.A (i,j)) x) +
      δ • ∑ j : Bool, Domain.crossForce (M.A (i,j)) (M.b T (i,j)) x := by
  have he (j : ι × Bool) : M.A j =ᶠ[𝓝 x] D.waveVelocity (axis 2) (M.H j) :=
    (eventually_mem_set.mpr (D.isOpen.mem_nhds hx)).mono fun _ hy => M.velocity j (subset_closure hy)
  have hp (j : ι × Bool) : Domain.meanForce (M.A j) x = M.primary j x := by
    rw [Line.meanForce_congr (he j),primary,indicator_of_mem hx]
  have hf (j : ι × Bool) : Domain.crossForce (M.A j) (M.b T j) x =
      component T (M.H j) (M.flux j) x := by
    have hh : (fun y => ⟪M.A j y,M.b T j y⟫) =ᶠ[𝓝 x]
        (fun y => ⟪D.waveVelocity (axis 2) (M.H j) y,M.b T j y⟫) :=
      (he j).mono fun _ hy => by dsimp only;rw [hy]
    rw [component,indicator_of_mem hx,Domain.crossForce,Domain.crossForce,gradient,gradient,
      hh.fderiv_eq,(he j).fderiv_eq,(he j).self_of_nhds]
    rfl
  simp only [Fintype.sum_bool,hp,hf]
  rw [add_comm (M.primary (i,true) x),add_comm (component T (M.H (i,true)) _ x)]
  rfl

def profileMoment : StrongDual ℝ (Point 3) :=
  (M.mode i).leading.val + δ • (M.mode i).moment T (M.n i)

theorem mean_moment (p : Point 3) :
    (∫ x, ⟪M.mean T δ i x,field p x⟫ ∂D.bulk) = M.profileMoment T δ i p := by
  have ha := moment_integrable D _ (M.primary_spec (i,false)).1.continuous.continuousOn p
  have hb := moment_integrable D _ (M.primary_spec (i,true)).1.continuous.continuousOn p
  have hc := moment_integrable D _ ((M.mode i).force_spec T (M.n i)).1.continuous.continuousOn p
  simp only [mean,Pi.add_apply,Pi.smul_apply,inner_add_left,real_inner_smul_left]
  erw [integral_add (ha.add hb) (hc.const_mul δ),integral_add ha hb,integral_const_mul]
  rfl

end Exterior

end NavierStokes.Three
